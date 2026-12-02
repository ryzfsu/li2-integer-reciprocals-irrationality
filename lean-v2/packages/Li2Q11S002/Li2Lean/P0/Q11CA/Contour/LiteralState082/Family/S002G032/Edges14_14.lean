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
def q11EdgeS002G032082E0U : Rat := ((12026380673951544146041 : Rat) / 5037412290602236045000)
def q11EdgeS002G032082E0LogArgument : Rat := ((145614801080531127402735479993050895935973681 : Rat) / 25375522585510466609490674353897242025000000)
def q11EdgeS002G032082E0AtanArgument : Rat := ((12026380673951544146041 : Rat) / 990438774350000000000)
theorem q11EdgeS002G032082E0U_exact : q11EdgeS002G032082X = q11EdgeS002G032082E0U := by
  have hBridge1 : q11EdgeS002G032082X = N3.frac (12026380673951544146041) (5037412290602236045000) := rfl
  have hBridge2 : q11EdgeS002G032082E0U = N3.frac (12026380673951544146041) (5037412290602236045000) := rfl
  have hInt3 : (5037412290602236045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5037412290602236045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (12026380673951544146041 : Int) * 5037412290602236045000 = (12026380673951544146041 : Int) * 5037412290602236045000 := rfl
  have hBridge6 : q11EdgeS002G032082X = q11EdgeS002G032082E0U := by simpa only [hBridge1, hBridge2] using N3.eq hInt3 hInt4 hInt5
  exact hBridge6
theorem q11EdgeS002G032082E0LogArgument_exact : q11EdgeS002G032082E0U ^ 2 + q11EdgeS002G032082Y ^ 2 = q11EdgeS002G032082E0LogArgument := by
  have hBridge1 : q11EdgeS002G032082E0U = N3.frac (12026380673951544146041) (5037412290602236045000) := rfl
  have hInt2 : (5037412290602236045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5037412290602236045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25375522585510466609490674353897242025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (12026380673951544146041 : Int) * (12026380673951544146041 : Int) * (25375522585510466609490674353897242025000000 : Int) = (144633832114795197184812979993050895935973681 : Int) * 5037412290602236045000 * 5037412290602236045000 := rfl
  have hBridge6 : (q11EdgeS002G032082E0U * q11EdgeS002G032082E0U) = N3.frac (144633832114795197184812979993050895935973681) (25375522585510466609490674353897242025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G032082E0U ^ 2) = (q11EdgeS002G032082E0U * q11EdgeS002G032082E0U) := pow_two q11EdgeS002G032082E0U
  have hBridge8 : (q11EdgeS002G032082E0U ^ 2) = N3.frac (144633832114795197184812979993050895935973681) (25375522585510466609490674353897242025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((144633832114795197184812979993050895935973681 : Int) * 1015020903420418664379626974155889681 + (39238758629437208716900000000000000 : Int) * 25375522585510466609490674353897242025000000) * (25375522585510466609490674353897242025000000 : Int) = (145614801080531127402735479993050895935973681 : Int) * 25375522585510466609490674353897242025000000 * 1015020903420418664379626974155889681 := rfl
  have hBridge21 : ((q11EdgeS002G032082E0U ^ 2) + (q11EdgeS002G032082Y ^ 2)) = N3.frac (145614801080531127402735479993050895935973681) (25375522585510466609490674353897242025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G032082E0LogArgument = N3.frac (145614801080531127402735479993050895935973681) (25375522585510466609490674353897242025000000) := rfl
  have hInt23 : (25375522585510466609490674353897242025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25375522585510466609490674353897242025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (145614801080531127402735479993050895935973681 : Int) * 25375522585510466609490674353897242025000000 = (145614801080531127402735479993050895935973681 : Int) * 25375522585510466609490674353897242025000000 := rfl
  have hBridge26 : ((q11EdgeS002G032082E0U ^ 2) + (q11EdgeS002G032082Y ^ 2)) = q11EdgeS002G032082E0LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G032082E0AtanArgument_exact : q11EdgeS002G032082E0U / q11EdgeS002G032082Y = q11EdgeS002G032082E0AtanArgument := by
  have hBridge1 : q11EdgeS002G032082E0U = N3.frac (12026380673951544146041) (5037412290602236045000) := rfl
  have hBridge2 : q11EdgeS002G032082Y = N3.frac (198087754870000000) (1007482458120447209) := rfl
  have hInt3 : (5037412290602236045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1007482458120447209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (990438774350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (198087754870000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (12026380673951544146041 : Int) * 1007482458120447209 * (990438774350000000000 : Int) = (12026380673951544146041 : Int) * 5037412290602236045000 * (198087754870000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G032082E0U / q11EdgeS002G032082Y) = N3.frac (12026380673951544146041) (990438774350000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G032082E0AtanArgument = N3.frac (12026380673951544146041) (990438774350000000000) := rfl
  have hInt10 : (990438774350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (990438774350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12026380673951544146041 : Int) * 990438774350000000000 = (12026380673951544146041 : Int) * 990438774350000000000 := rfl
  have hBridge13 : (q11EdgeS002G032082E0U / q11EdgeS002G032082Y) = q11EdgeS002G032082E0AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G032082E0LogK : Int := 3
def q11EdgeS002G032082E0LogDown : Rat := ((788679161309 : Rat) / 1099511627776)
def q11EdgeS002G032082E0LogUp : Rat := ((394339580655 : Rat) / 549755813888)
def q11EdgeS002G032082E0LogY : Rat := ((-310832466467 : Rat) / 1888190789085)
theorem q11EdgeS002G032082E0LogK_exact : logRed q11EdgeS002G032082E0LogArgument = q11EdgeS002G032082E0LogK := by
  have hBridge1 : q11EdgeS002G032082E0LogArgument = N3.frac (145614801080531127402735479993050895935973681) (25375522585510466609490674353897242025000000) := rfl
  have hInt2 : (25375522585510466609490674353897242025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-11567983735947775796465716043694883498303279 : Int) * 145614801080531127402735479993050895935973681 + (66381673320678493656923035171575320413721532 : Int) * 25375522585510466609490674353897242025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G032082E0LogArgument.num = (145614801080531127402735479993050895935973681 : Int) ∧ q11EdgeS002G032082E0LogArgument.den = (25375522585510466609490674353897242025000000 : Nat) := N3.canonical hInt2 (-11567983735947775796465716043694883498303279) (66381673320678493656923035171575320413721532) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 146 ≤ 145614801080531127402735479993050895935973681 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (145614801080531127402735479993050895935973681 : Nat) < 2 ^ (146 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 145614801080531127402735479993050895935973681 = 146 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25375522585510466609490674353897242025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25375522585510466609490674353897242025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25375522585510466609490674353897242025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (25375522585510466609490674353897242025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (101502090342041866437962697415588968100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (145614801080531127402735479993050895935973681 : Int) * 1 * (101502090342041866437962697415588968100000000 : Int) = (145614801080531127402735479993050895935973681 : Int) * 25375522585510466609490674353897242025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS002G032082E0LogArgument / pow2z (2 : Int)) = N3.frac (145614801080531127402735479993050895935973681) (101502090342041866437962697415588968100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt40 : 0 < (101502090342041866437962697415588968100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 101502090342041866437962697415588968099999999 rfl
  have hInt41 : (4 : Int) * 101502090342041866437962697415588968100000000 < (145614801080531127402735479993050895935973681 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 30836041873425916456355650316796815407921042 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS002G032082E0LogArgument / pow2z (2 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (146 : Int) - 144 = 2 := rfl
  have he : (Nat.log2 q11EdgeS002G032082E0LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G032082E0LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 145614801080531127402735479993050895935973681 : Int) - (Nat.log2 25375522585510466609490674353897242025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS002G032082E0LogArgument (2) he hBridge42
theorem q11EdgeS002G032082E0LogDown_exact : rdn (q11EdgeS002G032082E0LogArgument / pow2z q11EdgeS002G032082E0LogK) = q11EdgeS002G032082E0LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G032082E0LogK = pow2z (3 : Int) := by simp only [q11EdgeS002G032082E0LogK]
  have hBridge8 : pow2z q11EdgeS002G032082E0LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G032082E0LogArgument = N3.frac (145614801080531127402735479993050895935973681) (25375522585510466609490674353897242025000000) := rfl
  have hInt10 : (25375522585510466609490674353897242025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (203004180684083732875925394831177936200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (145614801080531127402735479993050895935973681 : Int) * 1 * (203004180684083732875925394831177936200000000 : Int) = (145614801080531127402735479993050895935973681 : Int) * 25375522585510466609490674353897242025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS002G032082E0LogArgument / pow2z q11EdgeS002G032082E0LogK) = N3.frac (145614801080531127402735479993050895935973681) (203004180684083732875925394831177936200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (203004180684083732875925394831177936200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (788679161309 : Int) * 203004180684083732875925394831177936200000000 ≤ (145614801080531127402735479993050895935973681 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 189367223503295769599973392216094586004563456 rfl
  have hInt18 : (145614801080531127402735479993050895935973681 : Int) * 1099511627776 < ((788679161309 : Int)+1) * 203004180684083732875925394831177936200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13636957180787963275952002615083350195436543 rfl
  have hBridge19 : (rdn (q11EdgeS002G032082E0LogArgument / pow2z q11EdgeS002G032082E0LogK)) = N3.frac (788679161309) 1099511627776 := root129_rdn_cert (788679161309 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G032082E0LogDown = N3.frac (788679161309) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (788679161309 : Int) * 1099511627776 = (788679161309 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G032082E0LogArgument / pow2z q11EdgeS002G032082E0LogK)) = q11EdgeS002G032082E0LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G032082E0LogUp_exact : rup (q11EdgeS002G032082E0LogArgument / pow2z q11EdgeS002G032082E0LogK) = q11EdgeS002G032082E0LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G032082E0LogK = pow2z (3 : Int) := by simp only [q11EdgeS002G032082E0LogK]
  have hBridge8 : pow2z q11EdgeS002G032082E0LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G032082E0LogArgument = N3.frac (145614801080531127402735479993050895935973681) (25375522585510466609490674353897242025000000) := rfl
  have hInt10 : (25375522585510466609490674353897242025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (203004180684083732875925394831177936200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (145614801080531127402735479993050895935973681 : Int) * 1 * (203004180684083732875925394831177936200000000 : Int) = (145614801080531127402735479993050895935973681 : Int) * 25375522585510466609490674353897242025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS002G032082E0LogArgument / pow2z q11EdgeS002G032082E0LogK) = N3.frac (145614801080531127402735479993050895935973681) (203004180684083732875925394831177936200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (203004180684083732875925394831177936200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((788679161310 : Int)-1) * 203004180684083732875925394831177936200000000 < (145614801080531127402735479993050895935973681 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 189367223503295769599973392216094586004563455 rfl
  have hInt18 : (145614801080531127402735479993050895935973681 : Int) * 1099511627776 ≤ (788679161310 : Int) * 203004180684083732875925394831177936200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13636957180787963275952002615083350195436544 rfl
  have hBridge19 : (rup (q11EdgeS002G032082E0LogArgument / pow2z q11EdgeS002G032082E0LogK)) = N3.frac (788679161310) 1099511627776 := root129_rup_cert (788679161310 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G032082E0LogUp = N3.frac (394339580655) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (788679161310 : Int) * 549755813888 = (394339580655 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G032082E0LogArgument / pow2z q11EdgeS002G032082E0LogK)) = q11EdgeS002G032082E0LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G032082E0LogY_exact : logCoordinate q11EdgeS002G032082E0LogDown = q11EdgeS002G032082E0LogY := by
  have hBridge1 : q11EdgeS002G032082E0LogDown = N3.frac (788679161309) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((788679161309 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-310832466467 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS002G032082E0LogDown - (1 : Rat)) = N3.frac (-310832466467) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((788679161309 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1888190789085 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS002G032082E0LogDown + (1 : Rat)) = N3.frac (1888190789085) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1888190789085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1888190789085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-310832466467 : Int) * 1099511627776 * (1888190789085 : Int) = (-310832466467 : Int) * 1099511627776 * (1888190789085 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G032082E0LogDown - (1 : Rat)) / (q11EdgeS002G032082E0LogDown + (1 : Rat))) = N3.frac (-310832466467) (1888190789085) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G032082E0LogDown = ((q11EdgeS002G032082E0LogDown - (1 : Rat)) / (q11EdgeS002G032082E0LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G032082E0LogDown = N3.frac (-310832466467) (1888190789085) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G032082E0LogY = N3.frac (-310832466467) (1888190789085) := rfl
  have hInt23 : (1888190789085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1888190789085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-310832466467 : Int) * 1888190789085 = (-310832466467 : Int) * 1888190789085 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G032082E0LogDown = q11EdgeS002G032082E0LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G032082E0LogH0 : Rat := ((44763019420642078834251700864736757901643360697019741769954546020795177491995259801800944643069092830292337379450858106691068 : Rat) / 44355703586070270938546204361463645391497958375090203106325154836930211794816653326351543124037964312239495006927896220703125)
def q11EdgeS002G032082E0LogH1 : Rat := ((4215785877190900152310646237854983140803120793137587554620848028615321291602681500009424012270035887 : Rat) / 12441069697257676774378296780986878757296966593613288210352761795660575749890199079096050122405078125)
def q11EdgeS002G032082E0LogH2 : Rat := ((711704682464571082186570613895368765154212621268182269563654454125971658208 : Rat) / 3489522264294130618261040715898009267613213487175714682983914891430906453125)
def q11EdgeS002G032082E0LogH3 : Rat := ((142834646080116202351868144979527135563572202364647 : Rat) / 978755519365710198612624580647041207928230713948125)
def q11EdgeS002G032082E0LogH4 : Rat := ((4454162268414379180185364 : Rat) / 39217909015839784506509475)
def q11EdgeS002G032082E0LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G032082E0LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G032082E0LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G032082E0LogP1 : Rat := ((96616822209958679462089 : Rat) / 3565264455985434955137225)
def q11EdgeS002G032082E0LogP2 : Rat := ((9334810333950764765970064403780233254388243921 : Rat) / 12711110641113119462501617930481054648418580700625)
def q11EdgeS002G032082E0LogP3 : Rat := ((901899710399006046902965963536364739162671152489469913069949604210969 : Rat) / 45318470964858839198195333972701419059911863469814476402388505083518265625)
def q11EdgeS002G032082E0LogP4 : Rat := ((87138683970833988413163321570376522624158176005939218708471009000139758477805831210193454241 : Rat) / 161572333730619178888029828324504918925934631085886859874711192151436048699872715312935715875390625)
def q11EdgeS002G032082E0LogP5 : Rat := ((8419062736819843666645269170021613039375949714926081520906535275458007813218271527842049548607849826974390715769449 : Rat) / 576048098520393129072028628070956433655817641234937702679547465414678075257359134108461599013480056003110324765297353515625)
def q11EdgeS002G032082E0LogP6 : Rat := ((813423087617810976139268626771767739791875185390630495731415883941972422180563406689285746404271290442770778912523807280665212057059918961 : Rat) / 2053763810592753647829058172452660860765376158750483834889725389214581139234355744378727764311425437640409016634668175424980097048581943008056640625)
theorem q11EdgeS002G032082E0LogH6_exact : hsum (q11EdgeS002G032082E0LogY ^ 2) 6 0 = q11EdgeS002G032082E0LogH6 := by
  have hBridge1 : q11EdgeS002G032082E0LogY = N3.frac (-310832466467) (1888190789085) := rfl
  have hInt2 : (1888190789085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1888190789085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3565264455985434955137225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-310832466467 : Int) * (-310832466467 : Int) * (3565264455985434955137225 : Int) = (96616822209958679462089 : Int) * 1888190789085 * 1888190789085 := rfl
  have hBridge6 : (q11EdgeS002G032082E0LogY * q11EdgeS002G032082E0LogY) = N3.frac (96616822209958679462089) (3565264455985434955137225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G032082E0LogY ^ 2) = (q11EdgeS002G032082E0LogY * q11EdgeS002G032082E0LogY) := pow_two q11EdgeS002G032082E0LogY
  have hBridge8 : (q11EdgeS002G032082E0LogY ^ 2) = N3.frac (96616822209958679462089) (3565264455985434955137225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G032082E0LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G032082E0LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G032082E0LogH5_exact : hsum (q11EdgeS002G032082E0LogY ^ 2) 5 1 = q11EdgeS002G032082E0LogH5 := by
  have hBridge1 : q11EdgeS002G032082E0LogY = N3.frac (-310832466467) (1888190789085) := rfl
  have hInt2 : (1888190789085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1888190789085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3565264455985434955137225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-310832466467 : Int) * (-310832466467 : Int) * (3565264455985434955137225 : Int) = (96616822209958679462089 : Int) * 1888190789085 * 1888190789085 := rfl
  have hBridge6 : (q11EdgeS002G032082E0LogY * q11EdgeS002G032082E0LogY) = N3.frac (96616822209958679462089) (3565264455985434955137225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G032082E0LogY ^ 2) = (q11EdgeS002G032082E0LogY * q11EdgeS002G032082E0LogY) := pow_two q11EdgeS002G032082E0LogY
  have hBridge8 : (q11EdgeS002G032082E0LogY ^ 2) = N3.frac (96616822209958679462089) (3565264455985434955137225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G032082E0LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G032082E0LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3565264455985434955137225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (96616822209958679462089 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3565264455985434955137225 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G032082E0LogY ^ 2) * q11EdgeS002G032082E0LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G032082E0LogY ^ 2) * q11EdgeS002G032082E0LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G032082E0LogY ^ 2) * q11EdgeS002G032082E0LogH6)) = q11EdgeS002G032082E0LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G032082E0LogY ^ 2) 5 0 q11EdgeS002G032082E0LogH6 q11EdgeS002G032082E0LogH5 q11EdgeS002G032082E0LogH6_exact hBridge32
theorem q11EdgeS002G032082E0LogH4_exact : hsum (q11EdgeS002G032082E0LogY ^ 2) 4 2 = q11EdgeS002G032082E0LogH4 := by
  have hBridge1 : q11EdgeS002G032082E0LogY = N3.frac (-310832466467) (1888190789085) := rfl
  have hInt2 : (1888190789085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1888190789085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3565264455985434955137225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-310832466467 : Int) * (-310832466467 : Int) * (3565264455985434955137225 : Int) = (96616822209958679462089 : Int) * 1888190789085 * 1888190789085 := rfl
  have hBridge6 : (q11EdgeS002G032082E0LogY * q11EdgeS002G032082E0LogY) = N3.frac (96616822209958679462089) (3565264455985434955137225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G032082E0LogY ^ 2) = (q11EdgeS002G032082E0LogY * q11EdgeS002G032082E0LogY) := pow_two q11EdgeS002G032082E0LogY
  have hBridge8 : (q11EdgeS002G032082E0LogY ^ 2) = N3.frac (96616822209958679462089) (3565264455985434955137225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G032082E0LogH4 = N3.frac (4454162268414379180185364) (39217909015839784506509475) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G032082E0LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3565264455985434955137225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (39217909015839784506509475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (96616822209958679462089 : Int) * (1 : Int) * (39217909015839784506509475 : Int) = (96616822209958679462089 : Int) * 3565264455985434955137225 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G032082E0LogY ^ 2) * q11EdgeS002G032082E0LogH5) = N3.frac (96616822209958679462089) (39217909015839784506509475) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (39217909015839784506509475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (39217909015839784506509475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 39217909015839784506509475 + (96616822209958679462089 : Int) * 9) * (39217909015839784506509475 : Int) = (4454162268414379180185364 : Int) * 9 * 39217909015839784506509475 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G032082E0LogY ^ 2) * q11EdgeS002G032082E0LogH5)) = N3.frac (4454162268414379180185364) (39217909015839784506509475) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (39217909015839784506509475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (39217909015839784506509475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4454162268414379180185364 : Int) * 39217909015839784506509475 = (4454162268414379180185364 : Int) * 39217909015839784506509475 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G032082E0LogY ^ 2) * q11EdgeS002G032082E0LogH5)) = q11EdgeS002G032082E0LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G032082E0LogY ^ 2) 4 1 q11EdgeS002G032082E0LogH5 q11EdgeS002G032082E0LogH4 q11EdgeS002G032082E0LogH5_exact hBridge32
theorem q11EdgeS002G032082E0LogH3_exact : hsum (q11EdgeS002G032082E0LogY ^ 2) 3 3 = q11EdgeS002G032082E0LogH3 := by
  have hBridge1 : q11EdgeS002G032082E0LogY = N3.frac (-310832466467) (1888190789085) := rfl
  have hInt2 : (1888190789085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1888190789085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3565264455985434955137225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-310832466467 : Int) * (-310832466467 : Int) * (3565264455985434955137225 : Int) = (96616822209958679462089 : Int) * 1888190789085 * 1888190789085 := rfl
  have hBridge6 : (q11EdgeS002G032082E0LogY * q11EdgeS002G032082E0LogY) = N3.frac (96616822209958679462089) (3565264455985434955137225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G032082E0LogY ^ 2) = (q11EdgeS002G032082E0LogY * q11EdgeS002G032082E0LogY) := pow_two q11EdgeS002G032082E0LogY
  have hBridge8 : (q11EdgeS002G032082E0LogY ^ 2) = N3.frac (96616822209958679462089) (3565264455985434955137225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G032082E0LogH3 = N3.frac (142834646080116202351868144979527135563572202364647) (978755519365710198612624580647041207928230713948125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G032082E0LogH4 = N3.frac (4454162268414379180185364) (39217909015839784506509475) := rfl
  have hInt19 : (3565264455985434955137225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (39217909015839784506509475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (139822217052244314087517797235291601132604387706875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (96616822209958679462089 : Int) * (4454162268414379180185364 : Int) * (139822217052244314087517797235291601132604387706875 : Int) = (430347003981698323478621106319362061566830665396 : Int) * 3565264455985434955137225 * 39217909015839784506509475 := rfl
  have hBridge23 : ((q11EdgeS002G032082E0LogY ^ 2) * q11EdgeS002G032082E0LogH4) = N3.frac (430347003981698323478621106319362061566830665396) (139822217052244314087517797235291601132604387706875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (139822217052244314087517797235291601132604387706875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (978755519365710198612624580647041207928230713948125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 139822217052244314087517797235291601132604387706875 + (430347003981698323478621106319362061566830665396 : Int) * 7) * (978755519365710198612624580647041207928230713948125 : Int) = (142834646080116202351868144979527135563572202364647 : Int) * 7 * 139822217052244314087517797235291601132604387706875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G032082E0LogY ^ 2) * q11EdgeS002G032082E0LogH4)) = N3.frac (142834646080116202351868144979527135563572202364647) (978755519365710198612624580647041207928230713948125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (978755519365710198612624580647041207928230713948125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (978755519365710198612624580647041207928230713948125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (142834646080116202351868144979527135563572202364647 : Int) * 978755519365710198612624580647041207928230713948125 = (142834646080116202351868144979527135563572202364647 : Int) * 978755519365710198612624580647041207928230713948125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G032082E0LogY ^ 2) * q11EdgeS002G032082E0LogH4)) = q11EdgeS002G032082E0LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G032082E0LogY ^ 2) 3 2 q11EdgeS002G032082E0LogH4 q11EdgeS002G032082E0LogH3 q11EdgeS002G032082E0LogH4_exact hBridge32
theorem q11EdgeS002G032082E0LogH2_exact : hsum (q11EdgeS002G032082E0LogY ^ 2) 2 4 = q11EdgeS002G032082E0LogH2 := by
  have hBridge1 : q11EdgeS002G032082E0LogY = N3.frac (-310832466467) (1888190789085) := rfl
  have hInt2 : (1888190789085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1888190789085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3565264455985434955137225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-310832466467 : Int) * (-310832466467 : Int) * (3565264455985434955137225 : Int) = (96616822209958679462089 : Int) * 1888190789085 * 1888190789085 := rfl
  have hBridge6 : (q11EdgeS002G032082E0LogY * q11EdgeS002G032082E0LogY) = N3.frac (96616822209958679462089) (3565264455985434955137225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G032082E0LogY ^ 2) = (q11EdgeS002G032082E0LogY * q11EdgeS002G032082E0LogY) := pow_two q11EdgeS002G032082E0LogY
  have hBridge8 : (q11EdgeS002G032082E0LogY ^ 2) = N3.frac (96616822209958679462089) (3565264455985434955137225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G032082E0LogH2 = N3.frac (711704682464571082186570613895368765154212621268182269563654454125971658208) (3489522264294130618261040715898009267613213487175714682983914891430906453125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G032082E0LogH3 = N3.frac (142834646080116202351868144979527135563572202364647) (978755519365710198612624580647041207928230713948125) := rfl
  have hInt19 : (3565264455985434955137225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (978755519365710198612624580647041207928230713948125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3489522264294130618261040715898009267613213487175714682983914891430906453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (96616822209958679462089 : Int) * (142834646080116202351868144979527135563572202364647 : Int) * (3489522264294130618261040715898009267613213487175714682983914891430906453125 : Int) = (13800229605744958534362470715766911631569923833039332966871475839790367583 : Int) * 3565264455985434955137225 * 978755519365710198612624580647041207928230713948125 := rfl
  have hBridge23 : ((q11EdgeS002G032082E0LogY ^ 2) * q11EdgeS002G032082E0LogH3) = N3.frac (13800229605744958534362470715766911631569923833039332966871475839790367583) (3489522264294130618261040715898009267613213487175714682983914891430906453125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3489522264294130618261040715898009267613213487175714682983914891430906453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3489522264294130618261040715898009267613213487175714682983914891430906453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3489522264294130618261040715898009267613213487175714682983914891430906453125 + (13800229605744958534362470715766911631569923833039332966871475839790367583 : Int) * 5) * (3489522264294130618261040715898009267613213487175714682983914891430906453125 : Int) = (711704682464571082186570613895368765154212621268182269563654454125971658208 : Int) * 5 * 3489522264294130618261040715898009267613213487175714682983914891430906453125 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G032082E0LogY ^ 2) * q11EdgeS002G032082E0LogH3)) = N3.frac (711704682464571082186570613895368765154212621268182269563654454125971658208) (3489522264294130618261040715898009267613213487175714682983914891430906453125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3489522264294130618261040715898009267613213487175714682983914891430906453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3489522264294130618261040715898009267613213487175714682983914891430906453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (711704682464571082186570613895368765154212621268182269563654454125971658208 : Int) * 3489522264294130618261040715898009267613213487175714682983914891430906453125 = (711704682464571082186570613895368765154212621268182269563654454125971658208 : Int) * 3489522264294130618261040715898009267613213487175714682983914891430906453125 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G032082E0LogY ^ 2) * q11EdgeS002G032082E0LogH3)) = q11EdgeS002G032082E0LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G032082E0LogY ^ 2) 2 3 q11EdgeS002G032082E0LogH3 q11EdgeS002G032082E0LogH2 q11EdgeS002G032082E0LogH3_exact hBridge32
theorem q11EdgeS002G032082E0LogH1_exact : hsum (q11EdgeS002G032082E0LogY ^ 2) 1 5 = q11EdgeS002G032082E0LogH1 := by
  have hBridge1 : q11EdgeS002G032082E0LogY = N3.frac (-310832466467) (1888190789085) := rfl
  have hInt2 : (1888190789085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1888190789085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3565264455985434955137225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-310832466467 : Int) * (-310832466467 : Int) * (3565264455985434955137225 : Int) = (96616822209958679462089 : Int) * 1888190789085 * 1888190789085 := rfl
  have hBridge6 : (q11EdgeS002G032082E0LogY * q11EdgeS002G032082E0LogY) = N3.frac (96616822209958679462089) (3565264455985434955137225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G032082E0LogY ^ 2) = (q11EdgeS002G032082E0LogY * q11EdgeS002G032082E0LogY) := pow_two q11EdgeS002G032082E0LogY
  have hBridge8 : (q11EdgeS002G032082E0LogY ^ 2) = N3.frac (96616822209958679462089) (3565264455985434955137225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G032082E0LogH1 = N3.frac (4215785877190900152310646237854983140803120793137587554620848028615321291602681500009424012270035887) (12441069697257676774378296780986878757296966593613288210352761795660575749890199079096050122405078125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G032082E0LogH2 = N3.frac (711704682464571082186570613895368765154212621268182269563654454125971658208) (3489522264294130618261040715898009267613213487175714682983914891430906453125) := rfl
  have hInt19 : (3565264455985434955137225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3489522264294130618261040715898009267613213487175714682983914891430906453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (12441069697257676774378296780986878757296966593613288210352761795660575749890199079096050122405078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (96616822209958679462089 : Int) * (711704682464571082186570613895368765154212621268182269563654454125971658208 : Int) * (12441069697257676774378296780986878757296966593613288210352761795660575749890199079096050122405078125 : Int) = (68762644771674560851213977526023555037465261933158151169927430061796041639281806977407304801676512 : Int) * 3565264455985434955137225 * 3489522264294130618261040715898009267613213487175714682983914891430906453125 := rfl
  have hBridge23 : ((q11EdgeS002G032082E0LogY ^ 2) * q11EdgeS002G032082E0LogH2) = N3.frac (68762644771674560851213977526023555037465261933158151169927430061796041639281806977407304801676512) (12441069697257676774378296780986878757296966593613288210352761795660575749890199079096050122405078125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (12441069697257676774378296780986878757296966593613288210352761795660575749890199079096050122405078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (12441069697257676774378296780986878757296966593613288210352761795660575749890199079096050122405078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 12441069697257676774378296780986878757296966593613288210352761795660575749890199079096050122405078125 + (68762644771674560851213977526023555037465261933158151169927430061796041639281806977407304801676512 : Int) * 3) * (12441069697257676774378296780986878757296966593613288210352761795660575749890199079096050122405078125 : Int) = (4215785877190900152310646237854983140803120793137587554620848028615321291602681500009424012270035887 : Int) * 3 * 12441069697257676774378296780986878757296966593613288210352761795660575749890199079096050122405078125 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G032082E0LogY ^ 2) * q11EdgeS002G032082E0LogH2)) = N3.frac (4215785877190900152310646237854983140803120793137587554620848028615321291602681500009424012270035887) (12441069697257676774378296780986878757296966593613288210352761795660575749890199079096050122405078125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (12441069697257676774378296780986878757296966593613288210352761795660575749890199079096050122405078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (12441069697257676774378296780986878757296966593613288210352761795660575749890199079096050122405078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4215785877190900152310646237854983140803120793137587554620848028615321291602681500009424012270035887 : Int) * 12441069697257676774378296780986878757296966593613288210352761795660575749890199079096050122405078125 = (4215785877190900152310646237854983140803120793137587554620848028615321291602681500009424012270035887 : Int) * 12441069697257676774378296780986878757296966593613288210352761795660575749890199079096050122405078125 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G032082E0LogY ^ 2) * q11EdgeS002G032082E0LogH2)) = q11EdgeS002G032082E0LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G032082E0LogY ^ 2) 1 4 q11EdgeS002G032082E0LogH2 q11EdgeS002G032082E0LogH1 q11EdgeS002G032082E0LogH2_exact hBridge32
theorem q11EdgeS002G032082E0LogH0_exact : hsum (q11EdgeS002G032082E0LogY ^ 2) 0 6 = q11EdgeS002G032082E0LogH0 := by
  have hBridge1 : q11EdgeS002G032082E0LogY = N3.frac (-310832466467) (1888190789085) := rfl
  have hInt2 : (1888190789085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1888190789085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3565264455985434955137225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-310832466467 : Int) * (-310832466467 : Int) * (3565264455985434955137225 : Int) = (96616822209958679462089 : Int) * 1888190789085 * 1888190789085 := rfl
  have hBridge6 : (q11EdgeS002G032082E0LogY * q11EdgeS002G032082E0LogY) = N3.frac (96616822209958679462089) (3565264455985434955137225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G032082E0LogY ^ 2) = (q11EdgeS002G032082E0LogY * q11EdgeS002G032082E0LogY) := pow_two q11EdgeS002G032082E0LogY
  have hBridge8 : (q11EdgeS002G032082E0LogY ^ 2) = N3.frac (96616822209958679462089) (3565264455985434955137225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G032082E0LogH0 = N3.frac (44763019420642078834251700864736757901643360697019741769954546020795177491995259801800944643069092830292337379450858106691068) (44355703586070270938546204361463645391497958375090203106325154836930211794816653326351543124037964312239495006927896220703125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G032082E0LogH1 = N3.frac (4215785877190900152310646237854983140803120793137587554620848028615321291602681500009424012270035887) (12441069697257676774378296780986878757296966593613288210352761795660575749890199079096050122405078125) := rfl
  have hInt19 : (3565264455985434955137225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (12441069697257676774378296780986878757296966593613288210352761795660575749890199079096050122405078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (44355703586070270938546204361463645391497958375090203106325154836930211794816653326351543124037964312239495006927896220703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (96616822209958679462089 : Int) * (4215785877190900152310646237854983140803120793137587554620848028615321291602681500009424012270035887 : Int) * (44355703586070270938546204361463645391497958375090203106325154836930211794816653326351543124037964312239495006927896220703125 : Int) = (407315834571807895705496503273112510145402321929538663629391183864965697178606475449401519031128518052842372522961885987943 : Int) * 3565264455985434955137225 * 12441069697257676774378296780986878757296966593613288210352761795660575749890199079096050122405078125 := rfl
  have hBridge23 : ((q11EdgeS002G032082E0LogY ^ 2) * q11EdgeS002G032082E0LogH1) = N3.frac (407315834571807895705496503273112510145402321929538663629391183864965697178606475449401519031128518052842372522961885987943) (44355703586070270938546204361463645391497958375090203106325154836930211794816653326351543124037964312239495006927896220703125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (44355703586070270938546204361463645391497958375090203106325154836930211794816653326351543124037964312239495006927896220703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (44355703586070270938546204361463645391497958375090203106325154836930211794816653326351543124037964312239495006927896220703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 44355703586070270938546204361463645391497958375090203106325154836930211794816653326351543124037964312239495006927896220703125 + (407315834571807895705496503273112510145402321929538663629391183864965697178606475449401519031128518052842372522961885987943 : Int) * 1) * (44355703586070270938546204361463645391497958375090203106325154836930211794816653326351543124037964312239495006927896220703125 : Int) = (44763019420642078834251700864736757901643360697019741769954546020795177491995259801800944643069092830292337379450858106691068 : Int) * 1 * 44355703586070270938546204361463645391497958375090203106325154836930211794816653326351543124037964312239495006927896220703125 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G032082E0LogY ^ 2) * q11EdgeS002G032082E0LogH1)) = N3.frac (44763019420642078834251700864736757901643360697019741769954546020795177491995259801800944643069092830292337379450858106691068) (44355703586070270938546204361463645391497958375090203106325154836930211794816653326351543124037964312239495006927896220703125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (44355703586070270938546204361463645391497958375090203106325154836930211794816653326351543124037964312239495006927896220703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (44355703586070270938546204361463645391497958375090203106325154836930211794816653326351543124037964312239495006927896220703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (44763019420642078834251700864736757901643360697019741769954546020795177491995259801800944643069092830292337379450858106691068 : Int) * 44355703586070270938546204361463645391497958375090203106325154836930211794816653326351543124037964312239495006927896220703125 = (44763019420642078834251700864736757901643360697019741769954546020795177491995259801800944643069092830292337379450858106691068 : Int) * 44355703586070270938546204361463645391497958375090203106325154836930211794816653326351543124037964312239495006927896220703125 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G032082E0LogY ^ 2) * q11EdgeS002G032082E0LogH1)) = q11EdgeS002G032082E0LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G032082E0LogY ^ 2) 0 5 q11EdgeS002G032082E0LogH1 q11EdgeS002G032082E0LogH0 q11EdgeS002G032082E0LogH1_exact hBridge32
theorem q11EdgeS002G032082E0LogP0_exact : (q11EdgeS002G032082E0LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G032082E0LogP0 := by
  have hBridge1 : q11EdgeS002G032082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G032082E0LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G032082E0LogP1_exact : (q11EdgeS002G032082E0LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G032082E0LogP1 := by
  have hBridge1 : q11EdgeS002G032082E0LogP1 = N3.frac (96616822209958679462089) (3565264455985434955137225) := rfl
  have hBridge2 : q11EdgeS002G032082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G032082E0LogY = N3.frac (-310832466467) (1888190789085) := rfl
  have hInt4 : (1888190789085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1888190789085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3565264455985434955137225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-310832466467 : Int) * (-310832466467 : Int) * (3565264455985434955137225 : Int) = (96616822209958679462089 : Int) * 1888190789085 * 1888190789085 := rfl
  have hBridge8 : (q11EdgeS002G032082E0LogY * q11EdgeS002G032082E0LogY) = N3.frac (96616822209958679462089) (3565264455985434955137225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G032082E0LogY ^ 2) = (q11EdgeS002G032082E0LogY * q11EdgeS002G032082E0LogY) := pow_two q11EdgeS002G032082E0LogY
  have hBridge10 : (q11EdgeS002G032082E0LogY ^ 2) = N3.frac (96616822209958679462089) (3565264455985434955137225) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3565264455985434955137225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3565264455985434955137225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (96616822209958679462089 : Int) * (3565264455985434955137225 : Int) = (96616822209958679462089 : Int) * 1 * 3565264455985434955137225 := rfl
  have hBridge15 : (q11EdgeS002G032082E0LogP0 * (q11EdgeS002G032082E0LogY ^ 2)) = N3.frac (96616822209958679462089) (3565264455985434955137225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3565264455985434955137225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3565264455985434955137225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (96616822209958679462089 : Int) * 3565264455985434955137225 = (96616822209958679462089 : Int) * 3565264455985434955137225 := rfl
  have hBridge19 : (q11EdgeS002G032082E0LogP0 * (q11EdgeS002G032082E0LogY ^ 2)) = q11EdgeS002G032082E0LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G032082E0LogY ^ 2) 0 q11EdgeS002G032082E0LogP0 q11EdgeS002G032082E0LogP1 q11EdgeS002G032082E0LogP0_exact hBridge19
theorem q11EdgeS002G032082E0LogP2_exact : (q11EdgeS002G032082E0LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G032082E0LogP2 := by
  have hBridge1 : q11EdgeS002G032082E0LogP2 = N3.frac (9334810333950764765970064403780233254388243921) (12711110641113119462501617930481054648418580700625) := rfl
  have hBridge2 : q11EdgeS002G032082E0LogP1 = N3.frac (96616822209958679462089) (3565264455985434955137225) := rfl
  have hBridge3 : q11EdgeS002G032082E0LogY = N3.frac (-310832466467) (1888190789085) := rfl
  have hInt4 : (1888190789085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1888190789085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3565264455985434955137225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-310832466467 : Int) * (-310832466467 : Int) * (3565264455985434955137225 : Int) = (96616822209958679462089 : Int) * 1888190789085 * 1888190789085 := rfl
  have hBridge8 : (q11EdgeS002G032082E0LogY * q11EdgeS002G032082E0LogY) = N3.frac (96616822209958679462089) (3565264455985434955137225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G032082E0LogY ^ 2) = (q11EdgeS002G032082E0LogY * q11EdgeS002G032082E0LogY) := pow_two q11EdgeS002G032082E0LogY
  have hBridge10 : (q11EdgeS002G032082E0LogY ^ 2) = N3.frac (96616822209958679462089) (3565264455985434955137225) := hBridge9.trans hBridge8
  have hInt11 : (3565264455985434955137225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3565264455985434955137225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (12711110641113119462501617930481054648418580700625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (96616822209958679462089 : Int) * (96616822209958679462089 : Int) * (12711110641113119462501617930481054648418580700625 : Int) = (9334810333950764765970064403780233254388243921 : Int) * 3565264455985434955137225 * 3565264455985434955137225 := rfl
  have hBridge15 : (q11EdgeS002G032082E0LogP1 * (q11EdgeS002G032082E0LogY ^ 2)) = N3.frac (9334810333950764765970064403780233254388243921) (12711110641113119462501617930481054648418580700625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (12711110641113119462501617930481054648418580700625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (12711110641113119462501617930481054648418580700625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (9334810333950764765970064403780233254388243921 : Int) * 12711110641113119462501617930481054648418580700625 = (9334810333950764765970064403780233254388243921 : Int) * 12711110641113119462501617930481054648418580700625 := rfl
  have hBridge19 : (q11EdgeS002G032082E0LogP1 * (q11EdgeS002G032082E0LogY ^ 2)) = q11EdgeS002G032082E0LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G032082E0LogY ^ 2) 1 q11EdgeS002G032082E0LogP1 q11EdgeS002G032082E0LogP2 q11EdgeS002G032082E0LogP1_exact hBridge19
theorem q11EdgeS002G032082E0LogP3_exact : (q11EdgeS002G032082E0LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G032082E0LogP3 := by
  have hBridge1 : q11EdgeS002G032082E0LogP3 = N3.frac (901899710399006046902965963536364739162671152489469913069949604210969) (45318470964858839198195333972701419059911863469814476402388505083518265625) := rfl
  have hBridge2 : q11EdgeS002G032082E0LogP2 = N3.frac (9334810333950764765970064403780233254388243921) (12711110641113119462501617930481054648418580700625) := rfl
  have hBridge3 : q11EdgeS002G032082E0LogY = N3.frac (-310832466467) (1888190789085) := rfl
  have hInt4 : (1888190789085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1888190789085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3565264455985434955137225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-310832466467 : Int) * (-310832466467 : Int) * (3565264455985434955137225 : Int) = (96616822209958679462089 : Int) * 1888190789085 * 1888190789085 := rfl
  have hBridge8 : (q11EdgeS002G032082E0LogY * q11EdgeS002G032082E0LogY) = N3.frac (96616822209958679462089) (3565264455985434955137225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G032082E0LogY ^ 2) = (q11EdgeS002G032082E0LogY * q11EdgeS002G032082E0LogY) := pow_two q11EdgeS002G032082E0LogY
  have hBridge10 : (q11EdgeS002G032082E0LogY ^ 2) = N3.frac (96616822209958679462089) (3565264455985434955137225) := hBridge9.trans hBridge8
  have hInt11 : (12711110641113119462501617930481054648418580700625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3565264455985434955137225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (45318470964858839198195333972701419059911863469814476402388505083518265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9334810333950764765970064403780233254388243921 : Int) * (96616822209958679462089 : Int) * (45318470964858839198195333972701419059911863469814476402388505083518265625 : Int) = (901899710399006046902965963536364739162671152489469913069949604210969 : Int) * 12711110641113119462501617930481054648418580700625 * 3565264455985434955137225 := rfl
  have hBridge15 : (q11EdgeS002G032082E0LogP2 * (q11EdgeS002G032082E0LogY ^ 2)) = N3.frac (901899710399006046902965963536364739162671152489469913069949604210969) (45318470964858839198195333972701419059911863469814476402388505083518265625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (45318470964858839198195333972701419059911863469814476402388505083518265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (45318470964858839198195333972701419059911863469814476402388505083518265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (901899710399006046902965963536364739162671152489469913069949604210969 : Int) * 45318470964858839198195333972701419059911863469814476402388505083518265625 = (901899710399006046902965963536364739162671152489469913069949604210969 : Int) * 45318470964858839198195333972701419059911863469814476402388505083518265625 := rfl
  have hBridge19 : (q11EdgeS002G032082E0LogP2 * (q11EdgeS002G032082E0LogY ^ 2)) = q11EdgeS002G032082E0LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G032082E0LogY ^ 2) 2 q11EdgeS002G032082E0LogP2 q11EdgeS002G032082E0LogP3 q11EdgeS002G032082E0LogP2_exact hBridge19
theorem q11EdgeS002G032082E0LogP4_exact : (q11EdgeS002G032082E0LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G032082E0LogP4 := by
  have hBridge1 : q11EdgeS002G032082E0LogP4 = N3.frac (87138683970833988413163321570376522624158176005939218708471009000139758477805831210193454241) (161572333730619178888029828324504918925934631085886859874711192151436048699872715312935715875390625) := rfl
  have hBridge2 : q11EdgeS002G032082E0LogP3 = N3.frac (901899710399006046902965963536364739162671152489469913069949604210969) (45318470964858839198195333972701419059911863469814476402388505083518265625) := rfl
  have hBridge3 : q11EdgeS002G032082E0LogY = N3.frac (-310832466467) (1888190789085) := rfl
  have hInt4 : (1888190789085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1888190789085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3565264455985434955137225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-310832466467 : Int) * (-310832466467 : Int) * (3565264455985434955137225 : Int) = (96616822209958679462089 : Int) * 1888190789085 * 1888190789085 := rfl
  have hBridge8 : (q11EdgeS002G032082E0LogY * q11EdgeS002G032082E0LogY) = N3.frac (96616822209958679462089) (3565264455985434955137225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G032082E0LogY ^ 2) = (q11EdgeS002G032082E0LogY * q11EdgeS002G032082E0LogY) := pow_two q11EdgeS002G032082E0LogY
  have hBridge10 : (q11EdgeS002G032082E0LogY ^ 2) = N3.frac (96616822209958679462089) (3565264455985434955137225) := hBridge9.trans hBridge8
  have hInt11 : (45318470964858839198195333972701419059911863469814476402388505083518265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3565264455985434955137225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (161572333730619178888029828324504918925934631085886859874711192151436048699872715312935715875390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (901899710399006046902965963536364739162671152489469913069949604210969 : Int) * (96616822209958679462089 : Int) * (161572333730619178888029828324504918925934631085886859874711192151436048699872715312935715875390625 : Int) = (87138683970833988413163321570376522624158176005939218708471009000139758477805831210193454241 : Int) * 45318470964858839198195333972701419059911863469814476402388505083518265625 * 3565264455985434955137225 := rfl
  have hBridge15 : (q11EdgeS002G032082E0LogP3 * (q11EdgeS002G032082E0LogY ^ 2)) = N3.frac (87138683970833988413163321570376522624158176005939218708471009000139758477805831210193454241) (161572333730619178888029828324504918925934631085886859874711192151436048699872715312935715875390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (161572333730619178888029828324504918925934631085886859874711192151436048699872715312935715875390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (161572333730619178888029828324504918925934631085886859874711192151436048699872715312935715875390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (87138683970833988413163321570376522624158176005939218708471009000139758477805831210193454241 : Int) * 161572333730619178888029828324504918925934631085886859874711192151436048699872715312935715875390625 = (87138683970833988413163321570376522624158176005939218708471009000139758477805831210193454241 : Int) * 161572333730619178888029828324504918925934631085886859874711192151436048699872715312935715875390625 := rfl
  have hBridge19 : (q11EdgeS002G032082E0LogP3 * (q11EdgeS002G032082E0LogY ^ 2)) = q11EdgeS002G032082E0LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G032082E0LogY ^ 2) 3 q11EdgeS002G032082E0LogP3 q11EdgeS002G032082E0LogP4 q11EdgeS002G032082E0LogP3_exact hBridge19
theorem q11EdgeS002G032082E0LogP5_exact : (q11EdgeS002G032082E0LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G032082E0LogP5 := by
  have hBridge1 : q11EdgeS002G032082E0LogP5 = N3.frac (8419062736819843666645269170021613039375949714926081520906535275458007813218271527842049548607849826974390715769449) (576048098520393129072028628070956433655817641234937702679547465414678075257359134108461599013480056003110324765297353515625) := rfl
  have hBridge2 : q11EdgeS002G032082E0LogP4 = N3.frac (87138683970833988413163321570376522624158176005939218708471009000139758477805831210193454241) (161572333730619178888029828324504918925934631085886859874711192151436048699872715312935715875390625) := rfl
  have hBridge3 : q11EdgeS002G032082E0LogY = N3.frac (-310832466467) (1888190789085) := rfl
  have hInt4 : (1888190789085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1888190789085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3565264455985434955137225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-310832466467 : Int) * (-310832466467 : Int) * (3565264455985434955137225 : Int) = (96616822209958679462089 : Int) * 1888190789085 * 1888190789085 := rfl
  have hBridge8 : (q11EdgeS002G032082E0LogY * q11EdgeS002G032082E0LogY) = N3.frac (96616822209958679462089) (3565264455985434955137225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G032082E0LogY ^ 2) = (q11EdgeS002G032082E0LogY * q11EdgeS002G032082E0LogY) := pow_two q11EdgeS002G032082E0LogY
  have hBridge10 : (q11EdgeS002G032082E0LogY ^ 2) = N3.frac (96616822209958679462089) (3565264455985434955137225) := hBridge9.trans hBridge8
  have hInt11 : (161572333730619178888029828324504918925934631085886859874711192151436048699872715312935715875390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3565264455985434955137225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (576048098520393129072028628070956433655817641234937702679547465414678075257359134108461599013480056003110324765297353515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (87138683970833988413163321570376522624158176005939218708471009000139758477805831210193454241 : Int) * (96616822209958679462089 : Int) * (576048098520393129072028628070956433655817641234937702679547465414678075257359134108461599013480056003110324765297353515625 : Int) = (8419062736819843666645269170021613039375949714926081520906535275458007813218271527842049548607849826974390715769449 : Int) * 161572333730619178888029828324504918925934631085886859874711192151436048699872715312935715875390625 * 3565264455985434955137225 := rfl
  have hBridge15 : (q11EdgeS002G032082E0LogP4 * (q11EdgeS002G032082E0LogY ^ 2)) = N3.frac (8419062736819843666645269170021613039375949714926081520906535275458007813218271527842049548607849826974390715769449) (576048098520393129072028628070956433655817641234937702679547465414678075257359134108461599013480056003110324765297353515625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (576048098520393129072028628070956433655817641234937702679547465414678075257359134108461599013480056003110324765297353515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (576048098520393129072028628070956433655817641234937702679547465414678075257359134108461599013480056003110324765297353515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8419062736819843666645269170021613039375949714926081520906535275458007813218271527842049548607849826974390715769449 : Int) * 576048098520393129072028628070956433655817641234937702679547465414678075257359134108461599013480056003110324765297353515625 = (8419062736819843666645269170021613039375949714926081520906535275458007813218271527842049548607849826974390715769449 : Int) * 576048098520393129072028628070956433655817641234937702679547465414678075257359134108461599013480056003110324765297353515625 := rfl
  have hBridge19 : (q11EdgeS002G032082E0LogP4 * (q11EdgeS002G032082E0LogY ^ 2)) = q11EdgeS002G032082E0LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G032082E0LogY ^ 2) 4 q11EdgeS002G032082E0LogP4 q11EdgeS002G032082E0LogP5 q11EdgeS002G032082E0LogP4_exact hBridge19
theorem q11EdgeS002G032082E0LogP6_exact : (q11EdgeS002G032082E0LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G032082E0LogP6 := by
  have hBridge1 : q11EdgeS002G032082E0LogP6 = N3.frac (813423087617810976139268626771767739791875185390630495731415883941972422180563406689285746404271290442770778912523807280665212057059918961) (2053763810592753647829058172452660860765376158750483834889725389214581139234355744378727764311425437640409016634668175424980097048581943008056640625) := rfl
  have hBridge2 : q11EdgeS002G032082E0LogP5 = N3.frac (8419062736819843666645269170021613039375949714926081520906535275458007813218271527842049548607849826974390715769449) (576048098520393129072028628070956433655817641234937702679547465414678075257359134108461599013480056003110324765297353515625) := rfl
  have hBridge3 : q11EdgeS002G032082E0LogY = N3.frac (-310832466467) (1888190789085) := rfl
  have hInt4 : (1888190789085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1888190789085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3565264455985434955137225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-310832466467 : Int) * (-310832466467 : Int) * (3565264455985434955137225 : Int) = (96616822209958679462089 : Int) * 1888190789085 * 1888190789085 := rfl
  have hBridge8 : (q11EdgeS002G032082E0LogY * q11EdgeS002G032082E0LogY) = N3.frac (96616822209958679462089) (3565264455985434955137225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G032082E0LogY ^ 2) = (q11EdgeS002G032082E0LogY * q11EdgeS002G032082E0LogY) := pow_two q11EdgeS002G032082E0LogY
  have hBridge10 : (q11EdgeS002G032082E0LogY ^ 2) = N3.frac (96616822209958679462089) (3565264455985434955137225) := hBridge9.trans hBridge8
  have hInt11 : (576048098520393129072028628070956433655817641234937702679547465414678075257359134108461599013480056003110324765297353515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3565264455985434955137225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2053763810592753647829058172452660860765376158750483834889725389214581139234355744378727764311425437640409016634668175424980097048581943008056640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8419062736819843666645269170021613039375949714926081520906535275458007813218271527842049548607849826974390715769449 : Int) * (96616822209958679462089 : Int) * (2053763810592753647829058172452660860765376158750483834889725389214581139234355744378727764311425437640409016634668175424980097048581943008056640625 : Int) = (813423087617810976139268626771767739791875185390630495731415883941972422180563406689285746404271290442770778912523807280665212057059918961 : Int) * 576048098520393129072028628070956433655817641234937702679547465414678075257359134108461599013480056003110324765297353515625 * 3565264455985434955137225 := rfl
  have hBridge15 : (q11EdgeS002G032082E0LogP5 * (q11EdgeS002G032082E0LogY ^ 2)) = N3.frac (813423087617810976139268626771767739791875185390630495731415883941972422180563406689285746404271290442770778912523807280665212057059918961) (2053763810592753647829058172452660860765376158750483834889725389214581139234355744378727764311425437640409016634668175424980097048581943008056640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2053763810592753647829058172452660860765376158750483834889725389214581139234355744378727764311425437640409016634668175424980097048581943008056640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2053763810592753647829058172452660860765376158750483834889725389214581139234355744378727764311425437640409016634668175424980097048581943008056640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (813423087617810976139268626771767739791875185390630495731415883941972422180563406689285746404271290442770778912523807280665212057059918961 : Int) * 2053763810592753647829058172452660860765376158750483834889725389214581139234355744378727764311425437640409016634668175424980097048581943008056640625 = (813423087617810976139268626771767739791875185390630495731415883941972422180563406689285746404271290442770778912523807280665212057059918961 : Int) * 2053763810592753647829058172452660860765376158750483834889725389214581139234355744378727764311425437640409016634668175424980097048581943008056640625 := rfl
  have hBridge19 : (q11EdgeS002G032082E0LogP5 * (q11EdgeS002G032082E0LogY ^ 2)) = q11EdgeS002G032082E0LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G032082E0LogY ^ 2) 5 q11EdgeS002G032082E0LogP5 q11EdgeS002G032082E0LogP6 q11EdgeS002G032082E0LogP5_exact hBridge19
def q11EdgeS002G032082E0LogPositive : QI := ⟨((1921044455987 : Rat) / 1099511627776), ((480261114071 : Rat) / 274877906944)⟩
theorem q11EdgeS002G032082E0LogPositive_exact : logPos q11EdgeS002G032082E0LogArgument q11EdgeS002G032082E0LogK = q11EdgeS002G032082E0LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G032082E0LogArgument q11EdgeS002G032082E0LogK q11EdgeS002G032082E0LogDown q11EdgeS002G032082E0LogUp q11EdgeS002G032082E0LogY q11EdgeS002G032082E0LogH0 q11EdgeS002G032082E0LogP6 q11EdgeS002G032082E0LogPositive
    q11EdgeS002G032082E0LogDown_exact q11EdgeS002G032082E0LogUp_exact q11EdgeS002G032082E0LogY_exact q11EdgeS002G032082E0LogH0_exact q11EdgeS002G032082E0LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G032082E0LogDown = N3.frac (788679161309) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G032082E0LogUp = N3.frac (394339580655) (549755813888) := rfl
  have hBridge6 : q11EdgeS002G032082E0LogY = N3.frac (-310832466467) (1888190789085) := rfl
  have hBridge7 : q11EdgeS002G032082E0LogH0 = N3.frac (44763019420642078834251700864736757901643360697019741769954546020795177491995259801800944643069092830292337379450858106691068) (44355703586070270938546204361463645391497958375090203106325154836930211794816653326351543124037964312239495006927896220703125) := rfl
  have hBridge8 : q11EdgeS002G032082E0LogP6 = N3.frac (813423087617810976139268626771767739791875185390630495731415883941972422180563406689285746404271290442770778912523807280665212057059918961) (2053763810592753647829058172452660860765376158750483834889725389214581139234355744378727764311425437640409016634668175424980097048581943008056640625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (788679161309 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 788679161308 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G032082E0LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1888190789085 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1888190789084 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-310832466467 : Int) * 1 < (0 : Int) * 1888190789085 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 310832466466 rfl
  have hBridge16 : q11EdgeS002G032082E0LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G032082E0LogY) = N3.frac (310832466467) (1888190789085) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-310832466467) (1888190789085))
  have hInt18 : (1888190789085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (44355703586070270938546204361463645391497958375090203106325154836930211794816653326351543124037964312239495006927896220703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (83752030954602389097713301156003709157313153774428055011385012266128061107931030757182610235484649866224561400633101906668422907275390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-310832466467 : Int) * (44763019420642078834251700864736757901643360697019741769954546020795177491995259801800944643069092830292337379450858106691068 : Int) * (83752030954602389097713301156003709157313153774428055011385012266128061107931030757182610235484649866224561400633101906668422907275390625 : Int) = (-13913799733028398736856712260076003203244857198049574630546395654123025292455929753266245191975697081135953080305209507322426502438416756 : Int) * 1888190789085 * 44355703586070270938546204361463645391497958375090203106325154836930211794816653326351543124037964312239495006927896220703125 := rfl
  have hBridge22 : (q11EdgeS002G032082E0LogY * q11EdgeS002G032082E0LogH0) = N3.frac (-13913799733028398736856712260076003203244857198049574630546395654123025292455929753266245191975697081135953080305209507322426502438416756) (83752030954602389097713301156003709157313153774428055011385012266128061107931030757182610235484649866224561400633101906668422907275390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (83752030954602389097713301156003709157313153774428055011385012266128061107931030757182610235484649866224561400633101906668422907275390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (83752030954602389097713301156003709157313153774428055011385012266128061107931030757182610235484649866224561400633101906668422907275390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-13913799733028398736856712260076003203244857198049574630546395654123025292455929753266245191975697081135953080305209507322426502438416756 : Int) * (83752030954602389097713301156003709157313153774428055011385012266128061107931030757182610235484649866224561400633101906668422907275390625 : Int) = (-27827599466056797473713424520152006406489714396099149261092791308246050584911859506532490383951394162271906160610419014644853004876833512 : Int) * 1 * 83752030954602389097713301156003709157313153774428055011385012266128061107931030757182610235484649866224561400633101906668422907275390625 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G032082E0LogY * q11EdgeS002G032082E0LogH0)) = N3.frac (-27827599466056797473713424520152006406489714396099149261092791308246050584911859506532490383951394162271906160610419014644853004876833512) (83752030954602389097713301156003709157313153774428055011385012266128061107931030757182610235484649866224561400633101906668422907275390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1888190789085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2053763810592753647829058172452660860765376158750483834889725389214581139234355744378727764311425437640409016634668175424980097048581943008056640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3877897910117347991877361547835757720496470926237922299825967436620038709678676425720072530383588298779385361601562993322830374666581818548664966774093017578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (310832466467 : Int) * (813423087617810976139268626771767739791875185390630495731415883941972422180563406689285746404271290442770778912523807280665212057059918961 : Int) * (3877897910117347991877361547835757720496470926237922299825967436620038709678676425720072530383588298779385361601562993322830374666581818548664966774093017578125 : Int) = (252838304605446833152753752552940634441170425121982561860422914383824306691278742128914695257386721712123365718894527052906539984179521351054769980787 : Int) * 1888190789085 * 2053763810592753647829058172452660860765376158750483834889725389214581139234355744378727764311425437640409016634668175424980097048581943008056640625 := rfl
  have hBridge32 : ((-q11EdgeS002G032082E0LogY) * q11EdgeS002G032082E0LogP6) = N3.frac (252838304605446833152753752552940634441170425121982561860422914383824306691278742128914695257386721712123365718894527052906539984179521351054769980787) (3877897910117347991877361547835757720496470926237922299825967436620038709678676425720072530383588298779385361601562993322830374666581818548664966774093017578125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1888190789085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1888190789085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3565264455985434955137225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-310832466467 : Int) * (-310832466467 : Int) * (3565264455985434955137225 : Int) = (96616822209958679462089 : Int) * 1888190789085 * 1888190789085 := rfl
  have hBridge37 : (q11EdgeS002G032082E0LogY * q11EdgeS002G032082E0LogY) = N3.frac (96616822209958679462089) (3565264455985434955137225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G032082E0LogY ^ 2) = (q11EdgeS002G032082E0LogY * q11EdgeS002G032082E0LogY) := pow_two q11EdgeS002G032082E0LogY
  have hBridge39 : (q11EdgeS002G032082E0LogY ^ 2) = N3.frac (96616822209958679462089) (3565264455985434955137225) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3565264455985434955137225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3565264455985434955137225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3565264455985434955137225 - (96616822209958679462089 : Int) * 1) * (3565264455985434955137225 : Int) = (3468647633775476275675136 : Int) * 1 * 3565264455985434955137225 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G032082E0LogY ^ 2)) = N3.frac (3468647633775476275675136) (3565264455985434955137225) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (3877897910117347991877361547835757720496470926237922299825967436620038709678676425720072530383588298779385361601562993322830374666581818548664966774093017578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3565264455985434955137225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (3772808883046389875906909269370781686649602766651833800352751202479964369974507227342948338892596465295913498579901420656731662691171666437347056025600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3468647633775476275675136 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (252838304605446833152753752552940634441170425121982561860422914383824306691278742128914695257386721712123365718894527052906539984179521351054769980787 : Int) * 3565264455985434955137225 * (3772808883046389875906909269370781686649602766651833800352751202479964369974507227342948338892596465295913498579901420656731662691171666437347056025600000000000 : Int) = (252838304605446833152753752552940634441170425121982561860422914383824306691278742128914695257386721712123365718894527052906539984179521351054769980787 : Int) * 3877897910117347991877361547835757720496470926237922299825967436620038709678676425720072530383588298779385361601562993322830374666581818548664966774093017578125 * (3468647633775476275675136 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G032082E0LogY) * q11EdgeS002G032082E0LogP6) / ((1 : Rat) - (q11EdgeS002G032082E0LogY ^ 2))) = N3.frac (252838304605446833152753752552940634441170425121982561860422914383824306691278742128914695257386721712123365718894527052906539984179521351054769980787) (3772808883046389875906909269370781686649602766651833800352751202479964369974507227342948338892596465295913498579901420656731662691171666437347056025600000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (3772808883046389875906909269370781686649602766651833800352751202479964369974507227342948338892596465295913498579901420656731662691171666437347056025600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1886404441523194937953454634685390843324801383325916900176375601239982184987253613671474169446298232647956749289950710328365831345585833218673528012800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (252838304605446833152753752552940634441170425121982561860422914383824306691278742128914695257386721712123365718894527052906539984179521351054769980787 : Int) * (1886404441523194937953454634685390843324801383325916900176375601239982184987253613671474169446298232647956749289950710328365831345585833218673528012800000000000 : Int) = (252838304605446833152753752552940634441170425121982561860422914383824306691278742128914695257386721712123365718894527052906539984179521351054769980787 : Int) * 1 * 3772808883046389875906909269370781686649602766651833800352751202479964369974507227342948338892596465295913498579901420656731662691171666437347056025600000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G032082E0LogY) * q11EdgeS002G032082E0LogP6) / ((1 : Rat) - (q11EdgeS002G032082E0LogY ^ 2)))) = N3.frac (252838304605446833152753752552940634441170425121982561860422914383824306691278742128914695257386721712123365718894527052906539984179521351054769980787) (1886404441523194937953454634685390843324801383325916900176375601239982184987253613671474169446298232647956749289950710328365831345585833218673528012800000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge61 : (q11EdgeS002G032082E0LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS002G032082E0LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS002G032082E0LogK : Rat) = N3.frac (3) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (3 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G032082E0LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((394339580655 : Int) * 1099511627776 - (788679161309 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS002G032082E0LogUp - q11EdgeS002G032082E0LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (788679161309 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (788679161309 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (788679161309 : Int) = (1 : Int) * 1099511627776 * (788679161309 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G032082E0LogUp - q11EdgeS002G032082E0LogDown) / q11EdgeS002G032082E0LogDown) = N3.frac (1) (788679161309) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (83752030954602389097713301156003709157313153774428055011385012266128061107931030757182610235484649866224561400633101906668422907275390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1886404441523194937953454634685390843324801383325916900176375601239982184987253613671474169446298232647956749289950710328365831345585833218673528012800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (29050628399457202044483201374155018987201941303219120262716184259095725648803705650540702209472992782778533939065240939056833802722021831567572331397120000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-27827599466056797473713424520152006406489714396099149261092791308246050584911859506532490383951394162271906160610419014644853004876833512 : Int) * 1886404441523194937953454634685390843324801383325916900176375601239982184987253613671474169446298232647956749289950710328365831345585833218673528012800000000000 - (252838304605446833152753752552940634441170425121982561860422914383824306691278742128914695257386721712123365718894527052906539984179521351054769980787 : Int) * 83752030954602389097713301156003709157313153774428055011385012266128061107931030757182610235484649866224561400633101906668422907275390625) * (29050628399457202044483201374155018987201941303219120262716184259095725648803705650540702209472992782778533939065240939056833802722021831567572331397120000000000 : Int) = (-9652413708052671650491239042413391459881836832153370852954120670940180102666989706515242271688533460687428670394121784671514397846241008351323454804388824699883 : Int) * 83752030954602389097713301156003709157313153774428055011385012266128061107931030757182610235484649866224561400633101906668422907275390625 * 1886404441523194937953454634685390843324801383325916900176375601239982184987253613671474169446298232647956749289950710328365831345585833218673528012800000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G032082E0LogY * q11EdgeS002G032082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS002G032082E0LogY) * q11EdgeS002G032082E0LogP6) / ((1 : Rat) - (q11EdgeS002G032082E0LogY ^ 2))))) = N3.frac (-9652413708052671650491239042413391459881836832153370852954120670940180102666989706515242271688533460687428670394121784671514397846241008351323454804388824699883) (29050628399457202044483201374155018987201941303219120262716184259095725648803705650540702209472992782778533939065240939056833802722021831567572331397120000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G032082E0LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (29050628399457202044483201374155018987201941303219120262716184259095725648803705650540702209472992782778533939065240939056833802722021831567572331397120000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (1418487714817246193578281317097413036484469790196246106577938684526158478945493439967807725071923475721608102493419967727384463023536222244510367744000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-9652413708052671650491239042413391459881836832153370852954120670940180102666989706515242271688533460687428670394121784671514397846241008351323454804388824699883 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 29050628399457202044483201374155018987201941303219120262716184259095725648803705650540702209472992782778533939065240939056833802722021831567572331397120000000000) * (1418487714817246193578281317097413036484469790196246106577938684526158478945493439967807725071923475721608102493419967727384463023536222244510367744000000000000000000000 : Int) = (2478353017464972512532085407623600146265842937672807934661910822689894483366099126673653294561718923635248188455652888701095738111308573849499586035558045967186634126369 : Int) * 29050628399457202044483201374155018987201941303219120262716184259095725648803705650540702209472992782778533939065240939056833802722021831567572331397120000000000 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G032082E0LogY * q11EdgeS002G032082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS002G032082E0LogY) * q11EdgeS002G032082E0LogP6) / ((1 : Rat) - (q11EdgeS002G032082E0LogY ^ 2))))) + ((q11EdgeS002G032082E0LogK : Rat) * L2.lo)) = N3.frac (2478353017464972512532085407623600146265842937672807934661910822689894483366099126673653294561718923635248188455652888701095738111308573849499586035558045967186634126369) (1418487714817246193578281317097413036484469790196246106577938684526158478945493439967807725071923475721608102493419967727384463023536222244510367744000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (83752030954602389097713301156003709157313153774428055011385012266128061107931030757182610235484649866224561400633101906668422907275390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1886404441523194937953454634685390843324801383325916900176375601239982184987253613671474169446298232647956749289950710328365831345585833218673528012800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (48417713999095336740805335623591698312003235505365200437860307098492876081339509417567837015788321304630889898442068231761389671203369719279287218995200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-27827599466056797473713424520152006406489714396099149261092791308246050584911859506532490383951394162271906160610419014644853004876833512 : Int) * 1886404441523194937953454634685390843324801383325916900176375601239982184987253613671474169446298232647956749289950710328365831345585833218673528012800000000000 + (252838304605446833152753752552940634441170425121982561860422914383824306691278742128914695257386721712123365718894527052906539984179521351054769980787 : Int) * 83752030954602389097713301156003709157313153774428055011385012266128061107931030757182610235484649866224561400633101906668422907275390625) * (48417713999095336740805335623591698312003235505365200437860307098492876081339509417567837015788321304630889898442068231761389671203369719279287218995200000000000 : Int) = (-16087356167108753114405794302180959802085442152275536265328429609398590566075335100706428356863268077933196069434536867549271607694532628064323661986503182152739 : Int) * 83752030954602389097713301156003709157313153774428055011385012266128061107931030757182610235484649866224561400633101906668422907275390625 * 1886404441523194937953454634685390843324801383325916900176375601239982184987253613671474169446298232647956749289950710328365831345585833218673528012800000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G032082E0LogY * q11EdgeS002G032082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS002G032082E0LogY) * q11EdgeS002G032082E0LogP6) / ((1 : Rat) - (q11EdgeS002G032082E0LogY ^ 2))))) = N3.frac (-16087356167108753114405794302180959802085442152275536265328429609398590566075335100706428356863268077933196069434536867549271607694532628064323661986503182152739) (48417713999095336740805335623591698312003235505365200437860307098492876081339509417567837015788321304630889898442068231761389671203369719279287218995200000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (48417713999095336740805335623591698312003235505365200437860307098492876081339509417567837015788321304630889898442068231761389671203369719279287218995200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (788679161309 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (48417713999095336740805335623591698312003235505365200437860307098492876081339509417567837015788321304630889898442068231761389671203369719279287218995200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-16087356167108753114405794302180959802085442152275536265328429609398590566075335100706428356863268077933196069434536867549271607694532628064323661986503182152739 : Int) * 788679161309 + (1 : Int) * 48417713999095336740805335623591698312003235505365200437860307098492876081339509417567837015788321304630889898442068231761389671203369719279287218995200000000000) * (48417713999095336740805335623591698312003235505365200437860307098492876081339509417567837015788321304630889898442068231761389671203369719279287218995200000000000 : Int) = (-16087356167047362226482833760850502956969839391761768890021031216672610826709348306721326993095687162210730545400754208783163767458299903464405574613703182152739 : Int) * 48417713999095336740805335623591698312003235505365200437860307098492876081339509417567837015788321304630889898442068231761389671203369719279287218995200000000000 * 788679161309 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G032082E0LogY * q11EdgeS002G032082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS002G032082E0LogY) * q11EdgeS002G032082E0LogP6) / ((1 : Rat) - (q11EdgeS002G032082E0LogY ^ 2))))) + ((q11EdgeS002G032082E0LogUp - q11EdgeS002G032082E0LogDown) / q11EdgeS002G032082E0LogDown)) = N3.frac (-16087356167047362226482833760850502956969839391761768890021031216672610826709348306721326993095687162210730545400754208783163767458299903464405574613703182152739) (48417713999095336740805335623591698312003235505365200437860307098492876081339509417567837015788321304630889898442068231761389671203369719279287218995200000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G032082E0LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (48417713999095336740805335623591698312003235505365200437860307098492876081339509417567837015788321304630889898442068231761389671203369719279287218995200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (472829238272415397859427105699137678828156596732082035525979561508719492981831146655935908357307825240536034164473322575794821007845407414836789248000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-16087356167047362226482833760850502956969839391761768890021031216672610826709348306721326993095687162210730545400754208783163767458299903464405574613703182152739 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 48417713999095336740805335623591698312003235505365200437860307098492876081339509417567837015788321304630889898442068231761389671203369719279287218995200000000000) * (472829238272415397859427105699137678828156596732082035525979561508719492981831146655935908357307825240536034164473322575794821007845407414836789248000000000000000000000 : Int) = (826117672615672060080498043932825395302048277421189470666976585506759602649206370272398319098332289003295822743389638644993366792123313501425815974162789100112704816117 : Int) * 48417713999095336740805335623591698312003235505365200437860307098492876081339509417567837015788321304630889898442068231761389671203369719279287218995200000000000 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G032082E0LogY * q11EdgeS002G032082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS002G032082E0LogY) * q11EdgeS002G032082E0LogP6) / ((1 : Rat) - (q11EdgeS002G032082E0LogY ^ 2))))) + ((q11EdgeS002G032082E0LogUp - q11EdgeS002G032082E0LogDown) / q11EdgeS002G032082E0LogDown)) + ((q11EdgeS002G032082E0LogK : Rat) * L2.hi)) = N3.frac (826117672615672060080498043932825395302048277421189470666976585506759602649206370272398319098332289003295822743389638644993366792123313501425815974162789100112704816117) (472829238272415397859427105699137678828156596732082035525979561508719492981831146655935908357307825240536034164473322575794821007845407414836789248000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (1418487714817246193578281317097413036484469790196246106577938684526158478945493439967807725071923475721608102493419967727384463023536222244510367744000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1921044455987 : Int) * 1418487714817246193578281317097413036484469790196246106577938684526158478945493439967807725071923475721608102493419967727384463023536222244510367744000000000000000000000 ≤ (2478353017464972512532085407623600146265842937672807934661910822689894483366099126673653294561718923635248188455652888701095738111308573849499586035558045967186634126369 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1133771249213860262235408175758605347699137752143178450920668214749367696086120232411488357463535463346819094601950834135830667993848785040793254587208371474530874425344 rfl
  have hInt115 : (2478353017464972512532085407623600146265842937672807934661910822689894483366099126673653294561718923635248188455652888701095738111308573849499586035558045967186634126369 : Int) * 1099511627776 < ((1921044455987 : Int)+1) * 1418487714817246193578281317097413036484469790196246106577938684526158478945493439967807725071923475721608102493419967727384463023536222244510367744000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 284716465603385931342873141338807688785332038053067655657270469776790782859373207556319367608388012374789007891469133591553795029687437203717113156791628525469125574655 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G032082E0LogY * q11EdgeS002G032082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS002G032082E0LogY) * q11EdgeS002G032082E0LogP6) / ((1 : Rat) - (q11EdgeS002G032082E0LogY ^ 2))))) + ((q11EdgeS002G032082E0LogK : Rat) * L2.lo))) = N3.frac (1921044455987) 1099511627776 := root129_rdn_cert (1921044455987 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (472829238272415397859427105699137678828156596732082035525979561508719492981831146655935908357307825240536034164473322575794821007845407414836789248000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1921044456284 : Int)-1) * 472829238272415397859427105699137678828156596732082035525979561508719492981831146655935908357307825240536034164473322575794821007845407414836789248000000000000000000000 < (826117672615672060080498043932825395302048277421189470666976585506759602649206370272398319098332289003295822743389638644993366792123313501425815974162789100112704816117 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 440954209331407543692498380950994733946633887601933279526907001102608567386421610493476860087125250485737367692860734746441078717700590551130957089110297426997429665791 rfl
  have hInt119 : (826117672615672060080498043932825395302048277421189470666976585506759602649206370272398319098332289003295822743389638644993366792123313501425815974162789100112704816117 : Int) * 1099511627776 ≤ (1921044456284 : Int) * 472829238272415397859427105699137678828156596732082035525979561508719492981831146655935908357307825240536034164473322575794821007845407414836789248000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 31875028941007854166928724748142944881522709130148755999072560406110925595409536162459048270182574754798666471612587829353742290144816863705832158889702573002570334208 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G032082E0LogY * q11EdgeS002G032082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS002G032082E0LogY) * q11EdgeS002G032082E0LogP6) / ((1 : Rat) - (q11EdgeS002G032082E0LogY ^ 2))))) + ((q11EdgeS002G032082E0LogUp - q11EdgeS002G032082E0LogDown) / q11EdgeS002G032082E0LogDown)) + ((q11EdgeS002G032082E0LogK : Rat) * L2.hi))) = N3.frac (1921044456284) 1099511627776 := root129_rup_cert (1921044456284 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G032082E0LogPositive.lo = N3.frac (1921044455987) (1099511627776) := rfl
  have hBridge122 : q11EdgeS002G032082E0LogPositive.hi = N3.frac (480261114071) (274877906944) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1921044455987 : Int) * 1099511627776 = (1921044455987 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G032082E0LogY * q11EdgeS002G032082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS002G032082E0LogY) * q11EdgeS002G032082E0LogP6) / ((1 : Rat) - (q11EdgeS002G032082E0LogY ^ 2))))) + ((q11EdgeS002G032082E0LogK : Rat) * L2.lo))) = q11EdgeS002G032082E0LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1921044456284 : Int) * 274877906944 = (480261114071 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G032082E0LogY * q11EdgeS002G032082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS002G032082E0LogY) * q11EdgeS002G032082E0LogP6) / ((1 : Rat) - (q11EdgeS002G032082E0LogY ^ 2))))) + ((q11EdgeS002G032082E0LogUp - q11EdgeS002G032082E0LogDown) / q11EdgeS002G032082E0LogDown)) + ((q11EdgeS002G032082E0LogK : Rat) * L2.hi))) = q11EdgeS002G032082E0LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G032082E0LogValue : QI := ⟨((1921044455987 : Rat) / 1099511627776), ((480261114071 : Rat) / 274877906944)⟩
theorem q11EdgeS002G032082E0LogValue_exact : logI q11EdgeS002G032082E0LogArgument = q11EdgeS002G032082E0LogValue := by
  refine q11LogI082_exact q11EdgeS002G032082E0LogArgument q11EdgeS002G032082E0LogK q11EdgeS002G032082E0LogPositive q11EdgeS002G032082E0LogValue q11EdgeS002G032082E0LogK_exact q11EdgeS002G032082E0LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G032082E0LogArgument = N3.frac (145614801080531127402735479993050895935973681) (25375522585510466609490674353897242025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25375522585510466609490674353897242025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25375522585510466609490674353897242024999999 rfl
  have hInt7 : (0 : Int) * 25375522585510466609490674353897242025000000 < (145614801080531127402735479993050895935973681 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 145614801080531127402735479993050895935973680 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G032082E0LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G032082E0LogPositive.lo = N3.frac (1921044455987) (1099511627776) := rfl
  have hBridge10 : q11EdgeS002G032082E0LogPositive.hi = N3.frac (480261114071) (274877906944) := rfl
  have hBridge11 : q11EdgeS002G032082E0LogValue.lo = N3.frac (1921044455987) (1099511627776) := rfl
  have hBridge12 : q11EdgeS002G032082E0LogValue.hi = N3.frac (480261114071) (274877906944) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1921044455987 : Int) * 1099511627776 = (1921044455987 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS002G032082E0LogPositive.lo = q11EdgeS002G032082E0LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (480261114071 : Int) * 274877906944 = (480261114071 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS002G032082E0LogPositive.hi = q11EdgeS002G032082E0LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G032082E0AtanMagnitude : Rat := ((12026380673951544146041 : Rat) / 990438774350000000000)
def q11EdgeS002G032082E0AtanReduced : Rat := ((990438774350000000000 : Rat) / 12026380673951544146041)
def q11EdgeS002G032082E0AtanRatio : Rat := ((990438774350000000000 : Rat) / 12026380673951544146041)
def q11EdgeS002G032082E0AtanDown : Rat := ((45275423193 : Rat) / 549755813888)
def q11EdgeS002G032082E0AtanUp : Rat := ((90550846387 : Rat) / 1099511627776)
def q11EdgeS002G032082E0AtanIndex : Nat := 0
theorem q11EdgeS002G032082E0AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G032082E0AtanArgument = q11EdgeS002G032082E0AtanMagnitude := by
  have hBridge1 : q11EdgeS002G032082E0AtanArgument = N3.frac (12026380673951544146041) (990438774350000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (990438774350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 990438774349999999999 rfl
  have hInt5 : (0 : Int) * 990438774350000000000 ≤ (12026380673951544146041 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12026380673951544146041 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G032082E0AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G032082E0AtanMagnitude = N3.frac (12026380673951544146041) (990438774350000000000) := rfl
  have hInt8 : (990438774350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (990438774350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (12026380673951544146041 : Int) * 990438774350000000000 = (12026380673951544146041 : Int) * 990438774350000000000 := rfl
  have hBridge11 : q11EdgeS002G032082E0AtanArgument = q11EdgeS002G032082E0AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G032082E0AtanReduced_exact : q11AtanPArg082 q11EdgeS002G032082E0AtanMagnitude = q11EdgeS002G032082E0AtanReduced := by
  have hBridge1 : q11EdgeS002G032082E0AtanMagnitude = N3.frac (12026380673951544146041) (990438774350000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (990438774350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 990438774349999999999 rfl
  have hInt5 : (1 : Int) * 990438774350000000000 < (12026380673951544146041 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11035941899601544146040 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G032082E0AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (990438774350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (12026380673951544146041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (12026380673951544146041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 990438774350000000000 * (12026380673951544146041 : Int) = (990438774350000000000 : Int) * 1 * (12026380673951544146041 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G032082E0AtanMagnitude) = N3.frac (990438774350000000000) (12026380673951544146041) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G032082E0AtanReduced = N3.frac (990438774350000000000) (12026380673951544146041) := rfl
  have hInt14 : (12026380673951544146041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (12026380673951544146041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (990438774350000000000 : Int) * 12026380673951544146041 = (990438774350000000000 : Int) * 12026380673951544146041 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G032082E0AtanMagnitude) = q11EdgeS002G032082E0AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G032082E0AtanIndex_exact : atIdx q11EdgeS002G032082E0AtanReduced = q11EdgeS002G032082E0AtanIndex := by
  have hBridge1 : q11EdgeS002G032082E0AtanReduced = N3.frac (990438774350000000000) (12026380673951544146041) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (12026380673951544146041 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12026380673951544146040 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (990438774350000000000 : Int) * 8 < (1 : Int) * 12026380673951544146041 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4102870479151544146040 rfl
  have hBridge13 : q11EdgeS002G032082E0AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G032082E0AtanIndex]
theorem q11EdgeS002G032082E0AtanRatio_exact : (q11EdgeS002G032082E0AtanReduced - (q11EdgeS002G032082E0AtanIndex : Rat) / 4) / (1 + q11EdgeS002G032082E0AtanReduced * ((q11EdgeS002G032082E0AtanIndex : Rat) / 4)) = q11EdgeS002G032082E0AtanRatio := by
  have hBridge1 : q11EdgeS002G032082E0AtanReduced = N3.frac (990438774350000000000) (12026380673951544146041) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G032082E0AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G032082E0AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G032082E0AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G032082E0AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (12026380673951544146041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (12026380673951544146041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((990438774350000000000 : Int) * 1 - (0 : Int) * 12026380673951544146041) * (12026380673951544146041 : Int) = (990438774350000000000 : Int) * 12026380673951544146041 * 1 := rfl
  have hBridge16 : (q11EdgeS002G032082E0AtanReduced - ((q11EdgeS002G032082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (990438774350000000000) (12026380673951544146041) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (12026380673951544146041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (990438774350000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 12026380673951544146041 * 1 := rfl
  have hBridge22 : (q11EdgeS002G032082E0AtanReduced * ((q11EdgeS002G032082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G032082E0AtanReduced * ((q11EdgeS002G032082E0AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (12026380673951544146041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (12026380673951544146041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (990438774350000000000 : Int) * 1 * (12026380673951544146041 : Int) = (990438774350000000000 : Int) * 12026380673951544146041 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G032082E0AtanReduced - ((q11EdgeS002G032082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G032082E0AtanReduced * ((q11EdgeS002G032082E0AtanIndex : Rat) / (4 : Rat))))) = N3.frac (990438774350000000000) (12026380673951544146041) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G032082E0AtanRatio = N3.frac (990438774350000000000) (12026380673951544146041) := rfl
  have hInt35 : (12026380673951544146041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (12026380673951544146041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (990438774350000000000 : Int) * 12026380673951544146041 = (990438774350000000000 : Int) * 12026380673951544146041 := rfl
  have hBridge38 : ((q11EdgeS002G032082E0AtanReduced - ((q11EdgeS002G032082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G032082E0AtanReduced * ((q11EdgeS002G032082E0AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G032082E0AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G032082E0AtanDown_exact : rdn q11EdgeS002G032082E0AtanRatio = q11EdgeS002G032082E0AtanDown := by
  have hBridge1 : q11EdgeS002G032082E0AtanRatio = N3.frac (990438774350000000000) (12026380673951544146041) := rfl
  have hInt2 : 0 < (12026380673951544146041 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (90550846386 : Int) * 12026380673951544146041 ≤ (990438774350000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11489430769943858942174 rfl
  have hInt4 : (990438774350000000000 : Int) * 1099511627776 < ((90550846386 : Int)+1) * 12026380673951544146041 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 536949904007685203866 rfl
  have hBridge5 : (rdn q11EdgeS002G032082E0AtanRatio) = N3.frac (90550846386) 1099511627776 := root129_rdn_cert (90550846386 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G032082E0AtanDown = N3.frac (45275423193) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (90550846386 : Int) * 549755813888 = (45275423193 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G032082E0AtanRatio) = q11EdgeS002G032082E0AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G032082E0AtanUp_exact : rup q11EdgeS002G032082E0AtanRatio = q11EdgeS002G032082E0AtanUp := by
  have hBridge1 : q11EdgeS002G032082E0AtanRatio = N3.frac (990438774350000000000) (12026380673951544146041) := rfl
  have hInt2 : 0 < (12026380673951544146041 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((90550846387 : Int)-1) * 12026380673951544146041 < (990438774350000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11489430769943858942173 rfl
  have hInt4 : (990438774350000000000 : Int) * 1099511627776 ≤ (90550846387 : Int) * 12026380673951544146041 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 536949904007685203867 rfl
  have hBridge5 : (rup q11EdgeS002G032082E0AtanRatio) = N3.frac (90550846387) 1099511627776 := root129_rup_cert (90550846387 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G032082E0AtanUp = N3.frac (90550846387) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (90550846387 : Int) * 1099511627776 = (90550846387 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G032082E0AtanRatio) = q11EdgeS002G032082E0AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G032082E0AtanH0 : Rat := ((12580251679286284971540416482142260951994672616825167418010421724637680289881721240116108411039304473144236762376335489 : Rat) / (5 * 2 ^ 390))
def q11EdgeS002G032082E0AtanH1 : Rat := ((41549543263546913296884929849633399550179805157142265029051320241116021851742982471802960257357 : Rat) / (15 * 2 ^ 312))
def q11EdgeS002G032082E0AtanH2 : Rat := ((27473942383722954931066929059792719768742967234893259941591109324386209 : Rat) / (5 * 2 ^ 234))
def q11EdgeS002G032082E0AtanH3 : Rat := ((90864667014417176261482078849446344848964860885 : Rat) / (7 * 2 ^ 156))
def q11EdgeS002G032082E0AtanH4 : Rat := ((300554293493862095418613 : Rat) / (9 * 2 ^ 78))
def q11EdgeS002G032082E0AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G032082E0AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G032082E0AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G032082E0AtanP1 : Rat := ((2049863945305242315249 : Rat) / (1 * 2 ^ 78))
def q11EdgeS002G032082E0AtanP2 : Rat := ((4201942194262373458127670465628569897932001 : Rat) / (1 * 2 ^ 156))
def q11EdgeS002G032082E0AtanP3 : Rat := ((8613409804275235785859989092458143885242521463329536602407383249 : Rat) / (1 * 2 ^ 234))
def q11EdgeS002G032082E0AtanP4 : Rat := ((17656318203922489844653541368434501619116672492724456150161978328687176155016419864001 : Rat) / (1 * 2 ^ 312))
def q11EdgeS002G032082E0AtanP5 : Rat := ((36193050093057324954522311581242583274639336692039749751886630388927021055450527126410571068843738948451249 : Rat) / (1 * 2 ^ 390))
def q11EdgeS002G032082E0AtanP6 : Rat := ((74190828456384755648751903978442043773229061442788446680542949484407276063509086527535777411725934917424548361340320907565796001 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS002G032082E0AtanH6_exact : hsum (-q11EdgeS002G032082E0AtanDown ^ 2) 6 0 = q11EdgeS002G032082E0AtanH6 := by
  have hBridge1 : q11EdgeS002G032082E0AtanDown = N3.frac (45275423193) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (45275423193 : Int) * (45275423193 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2049863945305242315249 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G032082E0AtanDown * q11EdgeS002G032082E0AtanDown) = N3.frac (2049863945305242315249) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G032082E0AtanDown ^ 2) = (q11EdgeS002G032082E0AtanDown * q11EdgeS002G032082E0AtanDown) := pow_two q11EdgeS002G032082E0AtanDown
  have hBridge8 : (q11EdgeS002G032082E0AtanDown ^ 2) = N3.frac (2049863945305242315249) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G032082E0AtanDown ^ 2)) = N3.frac (-2049863945305242315249) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2049863945305242315249) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G032082E0AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G032082E0AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G032082E0AtanH5_exact : hsum (-q11EdgeS002G032082E0AtanDown ^ 2) 5 1 = q11EdgeS002G032082E0AtanH5 := by
  have hBridge1 : q11EdgeS002G032082E0AtanDown = N3.frac (45275423193) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (45275423193 : Int) * (45275423193 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2049863945305242315249 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G032082E0AtanDown * q11EdgeS002G032082E0AtanDown) = N3.frac (2049863945305242315249) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G032082E0AtanDown ^ 2) = (q11EdgeS002G032082E0AtanDown * q11EdgeS002G032082E0AtanDown) := pow_two q11EdgeS002G032082E0AtanDown
  have hBridge8 : (q11EdgeS002G032082E0AtanDown ^ 2) = N3.frac (2049863945305242315249) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G032082E0AtanDown ^ 2)) = N3.frac (-2049863945305242315249) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2049863945305242315249) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G032082E0AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G032082E0AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-2049863945305242315249 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G032082E0AtanDown ^ 2)) * q11EdgeS002G032082E0AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G032082E0AtanDown ^ 2)) * q11EdgeS002G032082E0AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G032082E0AtanDown ^ 2)) * q11EdgeS002G032082E0AtanH6)) = q11EdgeS002G032082E0AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G032082E0AtanDown ^ 2) 5 0 q11EdgeS002G032082E0AtanH6 q11EdgeS002G032082E0AtanH5 q11EdgeS002G032082E0AtanH6_exact hBridge33
private theorem root158SharedFracBridge_490c0b7a53c80da0 : q11EdgeS002G032082E0AtanH4 = N3.frac (300554293493862095418613) (((9 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS002G032082E0AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G032082E0AtanH4_exact : hsum (-q11EdgeS002G032082E0AtanDown ^ 2) 4 2 = q11EdgeS002G032082E0AtanH4 := by
  have hBridge1 : q11EdgeS002G032082E0AtanDown = N3.frac (45275423193) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (45275423193 : Int) * (45275423193 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2049863945305242315249 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G032082E0AtanDown * q11EdgeS002G032082E0AtanDown) = N3.frac (2049863945305242315249) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G032082E0AtanDown ^ 2) = (q11EdgeS002G032082E0AtanDown * q11EdgeS002G032082E0AtanDown) := pow_two q11EdgeS002G032082E0AtanDown
  have hBridge8 : (q11EdgeS002G032082E0AtanDown ^ 2) = N3.frac (2049863945305242315249) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G032082E0AtanDown ^ 2)) = N3.frac (-2049863945305242315249) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2049863945305242315249) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G032082E0AtanH4 = N3.frac (300554293493862095418613) (((9 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_490c0b7a53c80da0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G032082E0AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-2049863945305242315249 : Int) * (1 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (-186351267755022028659 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G032082E0AtanDown ^ 2)) * q11EdgeS002G032082E0AtanH5) = N3.frac (-186351267755022028659) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 78 : Nat) : Int) + (-186351267755022028659 : Int) * 9) * (((9 * 2 ^ 78 : Nat) : Int) : Int) = (300554293493862095418613 : Int) * 9 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G032082E0AtanDown ^ 2)) * q11EdgeS002G032082E0AtanH5)) = N3.frac (300554293493862095418613) (((9 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (300554293493862095418613 : Int) * ((9 * 2 ^ 78 : Nat) : Int) = (300554293493862095418613 : Int) * ((9 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G032082E0AtanDown ^ 2)) * q11EdgeS002G032082E0AtanH5)) = q11EdgeS002G032082E0AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G032082E0AtanDown ^ 2) 4 1 q11EdgeS002G032082E0AtanH5 q11EdgeS002G032082E0AtanH4 q11EdgeS002G032082E0AtanH5_exact hBridge33
private theorem root158SharedFracBridge_1789dab36977c2c7 : q11EdgeS002G032082E0AtanH3 = N3.frac (90864667014417176261482078849446344848964860885) (((7 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS002G032082E0AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G032082E0AtanH3_exact : hsum (-q11EdgeS002G032082E0AtanDown ^ 2) 3 3 = q11EdgeS002G032082E0AtanH3 := by
  have hBridge1 : q11EdgeS002G032082E0AtanDown = N3.frac (45275423193) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (45275423193 : Int) * (45275423193 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2049863945305242315249 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G032082E0AtanDown * q11EdgeS002G032082E0AtanDown) = N3.frac (2049863945305242315249) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G032082E0AtanDown ^ 2) = (q11EdgeS002G032082E0AtanDown * q11EdgeS002G032082E0AtanDown) := pow_two q11EdgeS002G032082E0AtanDown
  have hBridge8 : (q11EdgeS002G032082E0AtanDown ^ 2) = N3.frac (2049863945305242315249) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G032082E0AtanDown ^ 2)) = N3.frac (-2049863945305242315249) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2049863945305242315249) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G032082E0AtanH3 = N3.frac (90864667014417176261482078849446344848964860885) (((7 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_1789dab36977c2c7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G032082E0AtanH4 = N3.frac (300554293493862095418613) (((9 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_490c0b7a53c80da0
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt22 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-2049863945305242315249 : Int) * (300554293493862095418613 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (-68455045537750875178317599331620554218703293 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((9 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G032082E0AtanDown ^ 2)) * q11EdgeS002G032082E0AtanH4) = N3.frac (-68455045537750875178317599331620554218703293) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((7 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 156 : Nat) : Int) + (-68455045537750875178317599331620554218703293 : Int) * 7) * (((7 * 2 ^ 156 : Nat) : Int) : Int) = (90864667014417176261482078849446344848964860885 : Int) * 7 * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G032082E0AtanDown ^ 2)) * q11EdgeS002G032082E0AtanH4)) = N3.frac (90864667014417176261482078849446344848964860885) (((7 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((7 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt31 : (((7 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt32 : (90864667014417176261482078849446344848964860885 : Int) * ((7 * 2 ^ 156 : Nat) : Int) = (90864667014417176261482078849446344848964860885 : Int) * ((7 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G032082E0AtanDown ^ 2)) * q11EdgeS002G032082E0AtanH4)) = q11EdgeS002G032082E0AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G032082E0AtanDown ^ 2) 3 2 q11EdgeS002G032082E0AtanH4 q11EdgeS002G032082E0AtanH3 q11EdgeS002G032082E0AtanH4_exact hBridge33
private theorem root158SharedFracBridge_d9623f762b2b2155 : q11EdgeS002G032082E0AtanH2 = N3.frac (27473942383722954931066929059792719768742967234893259941591109324386209) (((5 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS002G032082E0AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G032082E0AtanH2_exact : hsum (-q11EdgeS002G032082E0AtanDown ^ 2) 2 4 = q11EdgeS002G032082E0AtanH2 := by
  have hBridge1 : q11EdgeS002G032082E0AtanDown = N3.frac (45275423193) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (45275423193 : Int) * (45275423193 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2049863945305242315249 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G032082E0AtanDown * q11EdgeS002G032082E0AtanDown) = N3.frac (2049863945305242315249) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G032082E0AtanDown ^ 2) = (q11EdgeS002G032082E0AtanDown * q11EdgeS002G032082E0AtanDown) := pow_two q11EdgeS002G032082E0AtanDown
  have hBridge8 : (q11EdgeS002G032082E0AtanDown ^ 2) = N3.frac (2049863945305242315249) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G032082E0AtanDown ^ 2)) = N3.frac (-2049863945305242315249) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2049863945305242315249) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G032082E0AtanH2 = N3.frac (27473942383722954931066929059792719768742967234893259941591109324386209) (((5 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_d9623f762b2b2155
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G032082E0AtanH3 = N3.frac (90864667014417176261482078849446344848964860885) (((7 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_1789dab36977c2c7
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((7 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt22 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-2049863945305242315249 : Int) * (90864667014417176261482078849446344848964860885 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (-26608600687860043734418877863076408212293730757657255811797514162195 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((7 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G032082E0AtanDown ^ 2)) * q11EdgeS002G032082E0AtanH3) = N3.frac (-26608600687860043734418877863076408212293730757657255811797514162195) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((5 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 234 : Nat) : Int) + (-26608600687860043734418877863076408212293730757657255811797514162195 : Int) * 5) * (((5 * 2 ^ 234 : Nat) : Int) : Int) = (27473942383722954931066929059792719768742967234893259941591109324386209 : Int) * 5 * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G032082E0AtanDown ^ 2)) * q11EdgeS002G032082E0AtanH3)) = N3.frac (27473942383722954931066929059792719768742967234893259941591109324386209) (((5 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((5 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4)
  have hInt31 : (((5 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4)
  have hInt32 : (27473942383722954931066929059792719768742967234893259941591109324386209 : Int) * ((5 * 2 ^ 234 : Nat) : Int) = (27473942383722954931066929059792719768742967234893259941591109324386209 : Int) * ((5 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G032082E0AtanDown ^ 2)) * q11EdgeS002G032082E0AtanH3)) = q11EdgeS002G032082E0AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G032082E0AtanDown ^ 2) 2 3 q11EdgeS002G032082E0AtanH3 q11EdgeS002G032082E0AtanH2 q11EdgeS002G032082E0AtanH3_exact hBridge33
private theorem root158SharedFracBridge_ede1da1c9be6eae2 : q11EdgeS002G032082E0AtanH1 = N3.frac (41549543263546913296884929849633399550179805157142265029051320241116021851742982471802960257357) (((15 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS002G032082E0AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G032082E0AtanH1_exact : hsum (-q11EdgeS002G032082E0AtanDown ^ 2) 1 5 = q11EdgeS002G032082E0AtanH1 := by
  have hBridge1 : q11EdgeS002G032082E0AtanDown = N3.frac (45275423193) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (45275423193 : Int) * (45275423193 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2049863945305242315249 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G032082E0AtanDown * q11EdgeS002G032082E0AtanDown) = N3.frac (2049863945305242315249) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G032082E0AtanDown ^ 2) = (q11EdgeS002G032082E0AtanDown * q11EdgeS002G032082E0AtanDown) := pow_two q11EdgeS002G032082E0AtanDown
  have hBridge8 : (q11EdgeS002G032082E0AtanDown ^ 2) = N3.frac (2049863945305242315249) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G032082E0AtanDown ^ 2)) = N3.frac (-2049863945305242315249) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2049863945305242315249) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G032082E0AtanH1 = N3.frac (41549543263546913296884929849633399550179805157142265029051320241116021851742982471802960257357) (((15 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_ede1da1c9be6eae2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G032082E0AtanH2 = N3.frac (27473942383722954931066929059792719768742967234893259941591109324386209) (((5 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_d9623f762b2b2155
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((5 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4)
  have hInt22 : (((5 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4)
  have hInt23 : (-2049863945305242315249 : Int) * (27473942383722954931066929059792719768742967234893259941591109324386209 : Int) * (((5 * 2 ^ 312 : Nat) : Int) : Int) = (-56317843927787249964279282996888396051422515045369794658945387220569055803384423611006001041 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((5 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G032082E0AtanDown ^ 2)) * q11EdgeS002G032082E0AtanH2) = N3.frac (-56317843927787249964279282996888396051422515045369794658945387220569055803384423611006001041) (((5 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((5 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4)
  have hInt27 : (((15 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 15 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 14)
  have hInt28 : ((1 : Int) * ((5 * 2 ^ 312 : Nat) : Int) + (-56317843927787249964279282996888396051422515045369794658945387220569055803384423611006001041 : Int) * 3) * (((15 * 2 ^ 312 : Nat) : Int) : Int) = (41549543263546913296884929849633399550179805157142265029051320241116021851742982471802960257357 : Int) * 3 * ((5 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G032082E0AtanDown ^ 2)) * q11EdgeS002G032082E0AtanH2)) = N3.frac (41549543263546913296884929849633399550179805157142265029051320241116021851742982471802960257357) (((15 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((15 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 15 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 14)
  have hInt31 : (((15 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 15 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 14)
  have hInt32 : (41549543263546913296884929849633399550179805157142265029051320241116021851742982471802960257357 : Int) * ((15 * 2 ^ 312 : Nat) : Int) = (41549543263546913296884929849633399550179805157142265029051320241116021851742982471802960257357 : Int) * ((15 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G032082E0AtanDown ^ 2)) * q11EdgeS002G032082E0AtanH2)) = q11EdgeS002G032082E0AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G032082E0AtanDown ^ 2) 1 4 q11EdgeS002G032082E0AtanH2 q11EdgeS002G032082E0AtanH1 q11EdgeS002G032082E0AtanH2_exact hBridge33
private theorem root158SharedFracBridge_a656a9f660161014 : q11EdgeS002G032082E0AtanH0 = N3.frac (12580251679286284971540416482142260951994672616825167418010421724637680289881721240116108411039304473144236762376335489) (((5 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS002G032082E0AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G032082E0AtanH0_exact : hsum (-q11EdgeS002G032082E0AtanDown ^ 2) 0 6 = q11EdgeS002G032082E0AtanH0 := by
  have hBridge1 : q11EdgeS002G032082E0AtanDown = N3.frac (45275423193) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (45275423193 : Int) * (45275423193 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2049863945305242315249 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G032082E0AtanDown * q11EdgeS002G032082E0AtanDown) = N3.frac (2049863945305242315249) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G032082E0AtanDown ^ 2) = (q11EdgeS002G032082E0AtanDown * q11EdgeS002G032082E0AtanDown) := pow_two q11EdgeS002G032082E0AtanDown
  have hBridge8 : (q11EdgeS002G032082E0AtanDown ^ 2) = N3.frac (2049863945305242315249) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G032082E0AtanDown ^ 2)) = N3.frac (-2049863945305242315249) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2049863945305242315249) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G032082E0AtanH0 = N3.frac (12580251679286284971540416482142260951994672616825167418010421724637680289881721240116108411039304473144236762376335489) (((5 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_a656a9f660161014
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G032082E0AtanH1 = N3.frac (41549543263546913296884929849633399550179805157142265029051320241116021851742982471802960257357) (((15 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_ede1da1c9be6eae2
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((15 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 15 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 14)
  have hInt22 : (((5 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4)
  have hInt23 : (-2049863945305242315249 : Int) * (41549543263546913296884929849633399550179805157142265029051320241116021851742982471802960257357 : Int) * (((5 * 2 ^ 390 : Nat) : Int) : Int) = (-28390303559948376388876349903695465630843949723775515733032164720950676997386155536456790523868531913884194521845631 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((15 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G032082E0AtanDown ^ 2)) * q11EdgeS002G032082E0AtanH1) = N3.frac (-28390303559948376388876349903695465630843949723775515733032164720950676997386155536456790523868531913884194521845631) (((5 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((5 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4)
  have hInt27 : (((5 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4)
  have hInt28 : ((1 : Int) * ((5 * 2 ^ 390 : Nat) : Int) + (-28390303559948376388876349903695465630843949723775515733032164720950676997386155536456790523868531913884194521845631 : Int) * 1) * (((5 * 2 ^ 390 : Nat) : Int) : Int) = (12580251679286284971540416482142260951994672616825167418010421724637680289881721240116108411039304473144236762376335489 : Int) * 1 * ((5 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G032082E0AtanDown ^ 2)) * q11EdgeS002G032082E0AtanH1)) = N3.frac (12580251679286284971540416482142260951994672616825167418010421724637680289881721240116108411039304473144236762376335489) (((5 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((5 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4)
  have hInt31 : (((5 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4)
  have hInt32 : (12580251679286284971540416482142260951994672616825167418010421724637680289881721240116108411039304473144236762376335489 : Int) * ((5 * 2 ^ 390 : Nat) : Int) = (12580251679286284971540416482142260951994672616825167418010421724637680289881721240116108411039304473144236762376335489 : Int) * ((5 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G032082E0AtanDown ^ 2)) * q11EdgeS002G032082E0AtanH1)) = q11EdgeS002G032082E0AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G032082E0AtanDown ^ 2) 0 5 q11EdgeS002G032082E0AtanH1 q11EdgeS002G032082E0AtanH0 q11EdgeS002G032082E0AtanH1_exact hBridge33
theorem q11EdgeS002G032082E0AtanP0_exact : (q11EdgeS002G032082E0AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G032082E0AtanP0 := by
  have hBridge1 : q11EdgeS002G032082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G032082E0AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_b7920d311c8440b2 : q11EdgeS002G032082E0AtanP1 = N3.frac (2049863945305242315249) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS002G032082E0AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G032082E0AtanP1_exact : (q11EdgeS002G032082E0AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G032082E0AtanP1 := by
  have hBridge1 : q11EdgeS002G032082E0AtanP1 = N3.frac (2049863945305242315249) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_b7920d311c8440b2
  have hBridge2 : q11EdgeS002G032082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G032082E0AtanDown = N3.frac (45275423193) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (45275423193 : Int) * (45275423193 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2049863945305242315249 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G032082E0AtanDown * q11EdgeS002G032082E0AtanDown) = N3.frac (2049863945305242315249) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G032082E0AtanDown ^ 2) = (q11EdgeS002G032082E0AtanDown * q11EdgeS002G032082E0AtanDown) := pow_two q11EdgeS002G032082E0AtanDown
  have hBridge10 : (q11EdgeS002G032082E0AtanDown ^ 2) = N3.frac (2049863945305242315249) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (2049863945305242315249 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2049863945305242315249 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G032082E0AtanP0 * (q11EdgeS002G032082E0AtanDown ^ 2)) = N3.frac (2049863945305242315249) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2049863945305242315249 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (2049863945305242315249 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G032082E0AtanP0 * (q11EdgeS002G032082E0AtanDown ^ 2)) = q11EdgeS002G032082E0AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G032082E0AtanDown ^ 2) 0 q11EdgeS002G032082E0AtanP0 q11EdgeS002G032082E0AtanP1 q11EdgeS002G032082E0AtanP0_exact hBridge19
private theorem root158SharedFracBridge_9e3ca7ece7d3d088 : q11EdgeS002G032082E0AtanP2 = N3.frac (4201942194262373458127670465628569897932001) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS002G032082E0AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G032082E0AtanP2_exact : (q11EdgeS002G032082E0AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G032082E0AtanP2 := by
  have hBridge1 : q11EdgeS002G032082E0AtanP2 = N3.frac (4201942194262373458127670465628569897932001) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_9e3ca7ece7d3d088
  have hBridge2 : q11EdgeS002G032082E0AtanP1 = N3.frac (2049863945305242315249) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_b7920d311c8440b2
  have hBridge3 : q11EdgeS002G032082E0AtanDown = N3.frac (45275423193) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (45275423193 : Int) * (45275423193 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2049863945305242315249 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G032082E0AtanDown * q11EdgeS002G032082E0AtanDown) = N3.frac (2049863945305242315249) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G032082E0AtanDown ^ 2) = (q11EdgeS002G032082E0AtanDown * q11EdgeS002G032082E0AtanDown) := pow_two q11EdgeS002G032082E0AtanDown
  have hBridge10 : (q11EdgeS002G032082E0AtanDown ^ 2) = N3.frac (2049863945305242315249) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2049863945305242315249 : Int) * (2049863945305242315249 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (4201942194262373458127670465628569897932001 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G032082E0AtanP1 * (q11EdgeS002G032082E0AtanDown ^ 2)) = N3.frac (4201942194262373458127670465628569897932001) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4201942194262373458127670465628569897932001 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (4201942194262373458127670465628569897932001 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G032082E0AtanP1 * (q11EdgeS002G032082E0AtanDown ^ 2)) = q11EdgeS002G032082E0AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G032082E0AtanDown ^ 2) 1 q11EdgeS002G032082E0AtanP1 q11EdgeS002G032082E0AtanP2 q11EdgeS002G032082E0AtanP1_exact hBridge19
private theorem root158SharedFracBridge_4227a76b3920fe7c : q11EdgeS002G032082E0AtanP3 = N3.frac (8613409804275235785859989092458143885242521463329536602407383249) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS002G032082E0AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G032082E0AtanP3_exact : (q11EdgeS002G032082E0AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G032082E0AtanP3 := by
  have hBridge1 : q11EdgeS002G032082E0AtanP3 = N3.frac (8613409804275235785859989092458143885242521463329536602407383249) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_4227a76b3920fe7c
  have hBridge2 : q11EdgeS002G032082E0AtanP2 = N3.frac (4201942194262373458127670465628569897932001) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_9e3ca7ece7d3d088
  have hBridge3 : q11EdgeS002G032082E0AtanDown = N3.frac (45275423193) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (45275423193 : Int) * (45275423193 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2049863945305242315249 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G032082E0AtanDown * q11EdgeS002G032082E0AtanDown) = N3.frac (2049863945305242315249) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G032082E0AtanDown ^ 2) = (q11EdgeS002G032082E0AtanDown * q11EdgeS002G032082E0AtanDown) := pow_two q11EdgeS002G032082E0AtanDown
  have hBridge10 : (q11EdgeS002G032082E0AtanDown ^ 2) = N3.frac (2049863945305242315249) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4201942194262373458127670465628569897932001 : Int) * (2049863945305242315249 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (8613409804275235785859989092458143885242521463329536602407383249 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G032082E0AtanP2 * (q11EdgeS002G032082E0AtanDown ^ 2)) = N3.frac (8613409804275235785859989092458143885242521463329536602407383249) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8613409804275235785859989092458143885242521463329536602407383249 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (8613409804275235785859989092458143885242521463329536602407383249 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G032082E0AtanP2 * (q11EdgeS002G032082E0AtanDown ^ 2)) = q11EdgeS002G032082E0AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G032082E0AtanDown ^ 2) 2 q11EdgeS002G032082E0AtanP2 q11EdgeS002G032082E0AtanP3 q11EdgeS002G032082E0AtanP2_exact hBridge19
private theorem root158SharedFracBridge_dde61490d5510946 : q11EdgeS002G032082E0AtanP4 = N3.frac (17656318203922489844653541368434501619116672492724456150161978328687176155016419864001) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS002G032082E0AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G032082E0AtanP4_exact : (q11EdgeS002G032082E0AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G032082E0AtanP4 := by
  have hBridge1 : q11EdgeS002G032082E0AtanP4 = N3.frac (17656318203922489844653541368434501619116672492724456150161978328687176155016419864001) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_dde61490d5510946
  have hBridge2 : q11EdgeS002G032082E0AtanP3 = N3.frac (8613409804275235785859989092458143885242521463329536602407383249) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_4227a76b3920fe7c
  have hBridge3 : q11EdgeS002G032082E0AtanDown = N3.frac (45275423193) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (45275423193 : Int) * (45275423193 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2049863945305242315249 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G032082E0AtanDown * q11EdgeS002G032082E0AtanDown) = N3.frac (2049863945305242315249) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G032082E0AtanDown ^ 2) = (q11EdgeS002G032082E0AtanDown * q11EdgeS002G032082E0AtanDown) := pow_two q11EdgeS002G032082E0AtanDown
  have hBridge10 : (q11EdgeS002G032082E0AtanDown ^ 2) = N3.frac (2049863945305242315249) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (8613409804275235785859989092458143885242521463329536602407383249 : Int) * (2049863945305242315249 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (17656318203922489844653541368434501619116672492724456150161978328687176155016419864001 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G032082E0AtanP3 * (q11EdgeS002G032082E0AtanDown ^ 2)) = N3.frac (17656318203922489844653541368434501619116672492724456150161978328687176155016419864001) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (17656318203922489844653541368434501619116672492724456150161978328687176155016419864001 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (17656318203922489844653541368434501619116672492724456150161978328687176155016419864001 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G032082E0AtanP3 * (q11EdgeS002G032082E0AtanDown ^ 2)) = q11EdgeS002G032082E0AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G032082E0AtanDown ^ 2) 3 q11EdgeS002G032082E0AtanP3 q11EdgeS002G032082E0AtanP4 q11EdgeS002G032082E0AtanP3_exact hBridge19
private theorem root158SharedFracBridge_75beac862477c955 : q11EdgeS002G032082E0AtanP5 = N3.frac (36193050093057324954522311581242583274639336692039749751886630388927021055450527126410571068843738948451249) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS002G032082E0AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G032082E0AtanP5_exact : (q11EdgeS002G032082E0AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G032082E0AtanP5 := by
  have hBridge1 : q11EdgeS002G032082E0AtanP5 = N3.frac (36193050093057324954522311581242583274639336692039749751886630388927021055450527126410571068843738948451249) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_75beac862477c955
  have hBridge2 : q11EdgeS002G032082E0AtanP4 = N3.frac (17656318203922489844653541368434501619116672492724456150161978328687176155016419864001) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_dde61490d5510946
  have hBridge3 : q11EdgeS002G032082E0AtanDown = N3.frac (45275423193) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (45275423193 : Int) * (45275423193 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2049863945305242315249 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G032082E0AtanDown * q11EdgeS002G032082E0AtanDown) = N3.frac (2049863945305242315249) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G032082E0AtanDown ^ 2) = (q11EdgeS002G032082E0AtanDown * q11EdgeS002G032082E0AtanDown) := pow_two q11EdgeS002G032082E0AtanDown
  have hBridge10 : (q11EdgeS002G032082E0AtanDown ^ 2) = N3.frac (2049863945305242315249) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (17656318203922489844653541368434501619116672492724456150161978328687176155016419864001 : Int) * (2049863945305242315249 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (36193050093057324954522311581242583274639336692039749751886630388927021055450527126410571068843738948451249 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G032082E0AtanP4 * (q11EdgeS002G032082E0AtanDown ^ 2)) = N3.frac (36193050093057324954522311581242583274639336692039749751886630388927021055450527126410571068843738948451249) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (36193050093057324954522311581242583274639336692039749751886630388927021055450527126410571068843738948451249 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (36193050093057324954522311581242583274639336692039749751886630388927021055450527126410571068843738948451249 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G032082E0AtanP4 * (q11EdgeS002G032082E0AtanDown ^ 2)) = q11EdgeS002G032082E0AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G032082E0AtanDown ^ 2) 4 q11EdgeS002G032082E0AtanP4 q11EdgeS002G032082E0AtanP5 q11EdgeS002G032082E0AtanP4_exact hBridge19
private theorem root158SharedFracBridge_17ce5c174cdbe8a5 : q11EdgeS002G032082E0AtanP6 = N3.frac (74190828456384755648751903978442043773229061442788446680542949484407276063509086527535777411725934917424548361340320907565796001) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS002G032082E0AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G032082E0AtanP6_exact : (q11EdgeS002G032082E0AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G032082E0AtanP6 := by
  have hBridge1 : q11EdgeS002G032082E0AtanP6 = N3.frac (74190828456384755648751903978442043773229061442788446680542949484407276063509086527535777411725934917424548361340320907565796001) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_17ce5c174cdbe8a5
  have hBridge2 : q11EdgeS002G032082E0AtanP5 = N3.frac (36193050093057324954522311581242583274639336692039749751886630388927021055450527126410571068843738948451249) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_75beac862477c955
  have hBridge3 : q11EdgeS002G032082E0AtanDown = N3.frac (45275423193) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (45275423193 : Int) * (45275423193 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2049863945305242315249 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G032082E0AtanDown * q11EdgeS002G032082E0AtanDown) = N3.frac (2049863945305242315249) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G032082E0AtanDown ^ 2) = (q11EdgeS002G032082E0AtanDown * q11EdgeS002G032082E0AtanDown) := pow_two q11EdgeS002G032082E0AtanDown
  have hBridge10 : (q11EdgeS002G032082E0AtanDown ^ 2) = N3.frac (2049863945305242315249) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (36193050093057324954522311581242583274639336692039749751886630388927021055450527126410571068843738948451249 : Int) * (2049863945305242315249 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (74190828456384755648751903978442043773229061442788446680542949484407276063509086527535777411725934917424548361340320907565796001 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G032082E0AtanP5 * (q11EdgeS002G032082E0AtanDown ^ 2)) = N3.frac (74190828456384755648751903978442043773229061442788446680542949484407276063509086527535777411725934917424548361340320907565796001) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (74190828456384755648751903978442043773229061442788446680542949484407276063509086527535777411725934917424548361340320907565796001 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (74190828456384755648751903978442043773229061442788446680542949484407276063509086527535777411725934917424548361340320907565796001 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G032082E0AtanP5 * (q11EdgeS002G032082E0AtanDown ^ 2)) = q11EdgeS002G032082E0AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G032082E0AtanDown ^ 2) 5 q11EdgeS002G032082E0AtanP5 q11EdgeS002G032082E0AtanP6 q11EdgeS002G032082E0AtanP5_exact hBridge19
def q11EdgeS002G032082E0AtanSeries : QI := ⟨((172143849242361696844814135863682913978444120432532789373463440539074909654443299157263551677824473082117434670961363498058564963075599836128647586876783 : Rat) / (5 * 2 ^ 507)), ((172143849244269644812658843965271326565790119088207765733008948553543398320734870336217494263054171840231110833729522627264792740026749757029222561510033 : Rat) / (5 * 2 ^ 507))⟩
def q11EdgeS002G032082E0AtanShifted : QI := ⟨((172143849242361696844814135863682913978444120432532789373463440539074909654443299157263551677824473082117434670961363498058564963075599836128647586876783 : Rat) / (5 * 2 ^ 507)), ((172143849244269644812658843965271326565790119088207765733008948553543398320734870336217494263054171840231110833729522627264792740026749757029222561510033 : Rat) / (5 * 2 ^ 507))⟩
def q11EdgeS002G032082E0AtanPositive : QI := ⟨((59483095441943384358002761463086483904547073280772305884829019011549426140056210956198817355350407529995233181938890991092513947457885262778028555433991754753231983219 : Rat) / (95367431640625 * 2 ^ 507)), ((59483095441979775577682013287405485418436161066217009819434403124132706626976340800041544458273317406508526266240096672551732261936937656655631517843585017573869710733 : Rat) / (95367431640625 * 2 ^ 507))⟩
def q11EdgeS002G032082E0AtanValue : QI := ⟨((818380934499 : Rat) / 549755813888), ((204595233625 : Rat) / 137438953472)⟩
private theorem root158SharedFracBridge_2a78ed886eb6ca06 : q11EdgeS002G032082E0AtanSeries.lo = N3.frac (172143849242361696844814135863682913978444120432532789373463440539074909654443299157263551677824473082117434670961363498058564963075599836128647586876783) (((5 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G032082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_9227952d0961ed04 : q11EdgeS002G032082E0AtanSeries.hi = N3.frac (172143849244269644812658843965271326565790119088207765733008948553543398320734870336217494263054171840231110833729522627264792740026749757029222561510033) (((5 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G032082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G032082E0AtanSeries_exact : atser q11EdgeS002G032082E0AtanRatio = q11EdgeS002G032082E0AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G032082E0AtanRatio q11EdgeS002G032082E0AtanDown q11EdgeS002G032082E0AtanUp q11EdgeS002G032082E0AtanH0 q11EdgeS002G032082E0AtanP6 q11EdgeS002G032082E0AtanSeries
    q11EdgeS002G032082E0AtanDown_exact q11EdgeS002G032082E0AtanUp_exact q11EdgeS002G032082E0AtanH0_exact q11EdgeS002G032082E0AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G032082E0AtanDown = N3.frac (45275423193) (549755813888) := rfl
  have hBridge5 : q11EdgeS002G032082E0AtanUp = N3.frac (90550846387) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G032082E0AtanH0 = N3.frac (12580251679286284971540416482142260951994672616825167418010421724637680289881721240116108411039304473144236762376335489) (((5 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_a656a9f660161014
  have hBridge7 : q11EdgeS002G032082E0AtanP6 = N3.frac (74190828456384755648751903978442043773229061442788446680542949484407276063509086527535777411725934917424548361340320907565796001) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_17ce5c174cdbe8a5
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (45275423193 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 45275423193 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G032082E0AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((5 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4)
  have hInt14 : (((5 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4)
  have hInt15 : (45275423193 : Int) * (12580251679286284971540416482142260951994672616825167418010421724637680289881721240116108411039304473144236762376335489 : Int) * (((5 * 2 ^ 429 : Nat) : Int) : Int) = (569576218654135464287288317332463191831397860208248186943496973667371889718229845061513576766071302977983222745576769593019596377 : Int) * 549755813888 * ((5 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G032082E0AtanDown * q11EdgeS002G032082E0AtanH0) = N3.frac (569576218654135464287288317332463191831397860208248186943496973667371889718229845061513576766071302977983222745576769593019596377) (((5 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (45275423193 : Int) * (74190828456384755648751903978442043773229061442788446680542949484407276063509086527535777411725934917424548361340320907565796001 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (3359021155402086754831139714888463880656776280948446081432698116918960578543753037135037169764141903919971936706577709784467249437182051193 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G032082E0AtanDown * q11EdgeS002G032082E0AtanP6) = N3.frac (3359021155402086754831139714888463880656776280948446081432698116918960578543753037135037169764141903919971936706577709784467249437182051193) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (3359021155402086754831139714888463880656776280948446081432698116918960578543753037135037169764141903919971936706577709784467249437182051193 : Int) * 1 * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (258386242723237442679318439606804913896675098534495852417899855147612352195673310548849013058780146455382456669736746906497480725937080861 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G032082E0AtanDown * q11EdgeS002G032082E0AtanP6) / (13 : Rat)) = N3.frac (258386242723237442679318439606804913896675098534495852417899855147612352195673310548849013058780146455382456669736746906497480725937080861) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((5 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4)
  have hInt30 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt31 : (((5 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4)
  have hInt32 : ((569576218654135464287288317332463191831397860208248186943496973667371889718229845061513576766071302977983222745576769593019596377 : Int) * ((1 * 2 ^ 507 : Nat) : Int) - (258386242723237442679318439606804913896675098534495852417899855147612352195673310548849013058780146455382456669736746906497480725937080861 : Int) * ((5 * 2 ^ 429 : Nat) : Int)) * (((5 * 2 ^ 507 : Nat) : Int) : Int) = (172143849242361696844814135863682913978444120432532789373463440539074909654443299157263551677824473082117434670961363498058564963075599836128647586876783 : Int) * ((5 * 2 ^ 429 : Nat) : Int) * ((1 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G032082E0AtanDown * q11EdgeS002G032082E0AtanH0) - ((q11EdgeS002G032082E0AtanDown * q11EdgeS002G032082E0AtanP6) / (13 : Rat))) = N3.frac (172143849242361696844814135863682913978444120432532789373463440539074909654443299157263551677824473082117434670961363498058564963075599836128647586876783) (((5 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((5 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4)
  have hInt35 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt36 : (((5 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4)
  have hInt37 : ((569576218654135464287288317332463191831397860208248186943496973667371889718229845061513576766071302977983222745576769593019596377 : Int) * ((1 * 2 ^ 507 : Nat) : Int) + (258386242723237442679318439606804913896675098534495852417899855147612352195673310548849013058780146455382456669736746906497480725937080861 : Int) * ((5 * 2 ^ 429 : Nat) : Int)) * (((5 * 2 ^ 507 : Nat) : Int) : Int) = (172143849242364280707241368238109707162840188481671756124448785497599088652994775280785508410929961572248022472425917322625262330544664810935906957685393 : Int) * ((5 * 2 ^ 429 : Nat) : Int) * ((1 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G032082E0AtanDown * q11EdgeS002G032082E0AtanH0) + ((q11EdgeS002G032082E0AtanDown * q11EdgeS002G032082E0AtanP6) / (13 : Rat))) = N3.frac (172143849242364280707241368238109707162840188481671756124448785497599088652994775280785508410929961572248022472425917322625262330544664810935906957685393) (((5 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((90550846387 : Int) * 549755813888 - (45275423193 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS002G032082E0AtanUp - q11EdgeS002G032082E0AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4)
  have hInt47 : ((172143849242364280707241368238109707162840188481671756124448785497599088652994775280785508410929961572248022472425917322625262330544664810935906957685393 : Int) * 1099511627776 + (1 : Int) * ((5 * 2 ^ 507 : Nat) : Int)) * (((5 * 2 ^ 507 : Nat) : Int) : Int) = (172143849244269644812658843965271326565790119088207765733008948553543398320734870336217494263054171840231110833729522627264792740026749757029222561510033 : Int) * ((5 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G032082E0AtanDown * q11EdgeS002G032082E0AtanH0) + ((q11EdgeS002G032082E0AtanDown * q11EdgeS002G032082E0AtanP6) / (13 : Rat))) + (q11EdgeS002G032082E0AtanUp - q11EdgeS002G032082E0AtanDown)) = N3.frac (172143849244269644812658843965271326565790119088207765733008948553543398320734870336217494263054171840231110833729522627264792740026749757029222561510033) (((5 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G032082E0AtanSeries.lo = N3.frac (172143849242361696844814135863682913978444120432532789373463440539074909654443299157263551677824473082117434670961363498058564963075599836128647586876783) (((5 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2a78ed886eb6ca06
  have hBridge52 : q11EdgeS002G032082E0AtanSeries.hi = N3.frac (172143849244269644812658843965271326565790119088207765733008948553543398320734870336217494263054171840231110833729522627264792740026749757029222561510033) (((5 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_9227952d0961ed04
  have hInt53 : (((5 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4)
  have hInt54 : (((5 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4)
  have hInt55 : (172143849242361696844814135863682913978444120432532789373463440539074909654443299157263551677824473082117434670961363498058564963075599836128647586876783 : Int) * ((5 * 2 ^ 507 : Nat) : Int) = (172143849242361696844814135863682913978444120432532789373463440539074909654443299157263551677824473082117434670961363498058564963075599836128647586876783 : Int) * ((5 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G032082E0AtanDown * q11EdgeS002G032082E0AtanH0) - ((q11EdgeS002G032082E0AtanDown * q11EdgeS002G032082E0AtanP6) / (13 : Rat))) = q11EdgeS002G032082E0AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4)
  have hInt58 : (((5 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4)
  have hInt59 : (172143849244269644812658843965271326565790119088207765733008948553543398320734870336217494263054171840231110833729522627264792740026749757029222561510033 : Int) * ((5 * 2 ^ 507 : Nat) : Int) = (172143849244269644812658843965271326565790119088207765733008948553543398320734870336217494263054171840231110833729522627264792740026749757029222561510033 : Int) * ((5 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G032082E0AtanDown * q11EdgeS002G032082E0AtanH0) + ((q11EdgeS002G032082E0AtanDown * q11EdgeS002G032082E0AtanP6) / (13 : Rat))) + (q11EdgeS002G032082E0AtanUp - q11EdgeS002G032082E0AtanDown)) = q11EdgeS002G032082E0AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_3d240181cd8e9c5a : q11EdgeS002G032082E0AtanShifted.lo = N3.frac (172143849242361696844814135863682913978444120432532789373463440539074909654443299157263551677824473082117434670961363498058564963075599836128647586876783) (((5 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G032082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_4ff1014110168c86 : q11EdgeS002G032082E0AtanShifted.hi = N3.frac (172143849244269644812658843965271326565790119088207765733008948553543398320734870336217494263054171840231110833729522627264792740026749757029222561510033) (((5 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G032082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G032082E0AtanShifted_exact : atanS q11EdgeS002G032082E0AtanReduced = q11EdgeS002G032082E0AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G032082E0AtanReduced q11EdgeS002G032082E0AtanRatio q11EdgeS002G032082E0AtanIndex q11EdgeS002G032082E0AtanSeries q11EdgeS002G032082E0AtanShifted
    q11EdgeS002G032082E0AtanIndex_exact q11EdgeS002G032082E0AtanRatio_exact q11EdgeS002G032082E0AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G032082E0AtanSeries.lo = N3.frac (172143849242361696844814135863682913978444120432532789373463440539074909654443299157263551677824473082117434670961363498058564963075599836128647586876783) (((5 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2a78ed886eb6ca06
  have hBridge5 : q11EdgeS002G032082E0AtanSeries.hi = N3.frac (172143849244269644812658843965271326565790119088207765733008948553543398320734870336217494263054171840231110833729522627264792740026749757029222561510033) (((5 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_9227952d0961ed04
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4)
  have hInt8 : (((5 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4)
  have hInt9 : ((0 : Int) * ((5 * 2 ^ 507 : Nat) : Int) + (172143849242361696844814135863682913978444120432532789373463440539074909654443299157263551677824473082117434670961363498058564963075599836128647586876783 : Int) * 1) * (((5 * 2 ^ 507 : Nat) : Int) : Int) = (172143849242361696844814135863682913978444120432532789373463440539074909654443299157263551677824473082117434670961363498058564963075599836128647586876783 : Int) * 1 * ((5 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G032082E0AtanSeries.lo) = N3.frac (172143849242361696844814135863682913978444120432532789373463440539074909654443299157263551677824473082117434670961363498058564963075599836128647586876783) (((5 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4)
  have hInt13 : (((5 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4)
  have hInt14 : ((0 : Int) * ((5 * 2 ^ 507 : Nat) : Int) + (172143849244269644812658843965271326565790119088207765733008948553543398320734870336217494263054171840231110833729522627264792740026749757029222561510033 : Int) * 1) * (((5 * 2 ^ 507 : Nat) : Int) : Int) = (172143849244269644812658843965271326565790119088207765733008948553543398320734870336217494263054171840231110833729522627264792740026749757029222561510033 : Int) * 1 * ((5 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G032082E0AtanSeries.hi) = N3.frac (172143849244269644812658843965271326565790119088207765733008948553543398320734870336217494263054171840231110833729522627264792740026749757029222561510033) (((5 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G032082E0AtanShifted.lo = N3.frac (172143849242361696844814135863682913978444120432532789373463440539074909654443299157263551677824473082117434670961363498058564963075599836128647586876783) (((5 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_3d240181cd8e9c5a
  have hBridge17 : q11EdgeS002G032082E0AtanShifted.hi = N3.frac (172143849244269644812658843965271326565790119088207765733008948553543398320734870336217494263054171840231110833729522627264792740026749757029222561510033) (((5 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_4ff1014110168c86
  have hInt18 : (((5 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4)
  have hInt19 : (((5 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4)
  have hInt20 : (172143849242361696844814135863682913978444120432532789373463440539074909654443299157263551677824473082117434670961363498058564963075599836128647586876783 : Int) * ((5 * 2 ^ 507 : Nat) : Int) = (172143849242361696844814135863682913978444120432532789373463440539074909654443299157263551677824473082117434670961363498058564963075599836128647586876783 : Int) * ((5 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G032082E0AtanSeries.lo) = q11EdgeS002G032082E0AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4)
  have hInt23 : (((5 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4)
  have hInt24 : (172143849244269644812658843965271326565790119088207765733008948553543398320734870336217494263054171840231110833729522627264792740026749757029222561510033 : Int) * ((5 * 2 ^ 507 : Nat) : Int) = (172143849244269644812658843965271326565790119088207765733008948553543398320734870336217494263054171840231110833729522627264792740026749757029222561510033 : Int) * ((5 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G032082E0AtanSeries.hi) = q11EdgeS002G032082E0AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G032082E0AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_759403ab495fb5b2 : q11EdgeS002G032082E0AtanPositive.lo = N3.frac (59483095441943384358002761463086483904547073280772305884829019011549426140056210956198817355350407529995233181938890991092513947457885262778028555433991754753231983219) (((95367431640625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G032082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_50e4698cd26aed8e : q11EdgeS002G032082E0AtanPositive.hi = N3.frac (59483095441979775577682013287405485418436161066217009819434403124132706626976340800041544458273317406508526266240096672551732261936937656655631517843585017573869710733) (((95367431640625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G032082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G032082E0AtanPositive_exact : atanP q11EdgeS002G032082E0AtanMagnitude = q11EdgeS002G032082E0AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G032082E0AtanMagnitude q11EdgeS002G032082E0AtanReduced q11EdgeS002G032082E0AtanShifted q11EdgeS002G032082E0AtanPositive
    q11EdgeS002G032082E0AtanReduced_exact q11EdgeS002G032082E0AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G032082E0AtanMagnitude = N3.frac (12026380673951544146041) (990438774350000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (990438774350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 990438774349999999999 rfl
  have hInt7 : (1 : Int) * 990438774350000000000 < (12026380673951544146041 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11035941899601544146040 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G032082E0AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G032082E0AtanShifted.lo = N3.frac (172143849242361696844814135863682913978444120432532789373463440539074909654443299157263551677824473082117434670961363498058564963075599836128647586876783) (((5 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_3d240181cd8e9c5a
  have hBridge24 : q11EdgeS002G032082E0AtanShifted.hi = N3.frac (172143849244269644812658843965271326565790119088207765733008948553543398320734870336217494263054171840231110833729522627264792740026749757029222561510033) (((5 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_4ff1014110168c86
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4)
  have hInt32 : (((95367431640625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95367431640625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95367431640624)
  have hInt33 : ((157079632679489661923 : Int) * ((5 * 2 ^ 507 : Nat) : Int) - (172143849244269644812658843965271326565790119088207765733008948553543398320734870336217494263054171840231110833729522627264792740026749757029222561510033 : Int) * 100000000000000000000) * (((95367431640625 * 2 ^ 507 : Nat) : Int) : Int) = (59483095441943384358002761463086483904547073280772305884829019011549426140056210956198817355350407529995233181938890991092513947457885262778028555433991754753231983219 : Int) * 100000000000000000000 * ((5 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G032082E0AtanShifted.hi) = N3.frac (59483095441943384358002761463086483904547073280772305884829019011549426140056210956198817355350407529995233181938890991092513947457885262778028555433991754753231983219) (((95367431640625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4)
  have hInt42 : (((95367431640625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95367431640625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95367431640624)
  have hInt43 : ((314159265358979323847 : Int) * ((5 * 2 ^ 507 : Nat) : Int) - (172143849242361696844814135863682913978444120432532789373463440539074909654443299157263551677824473082117434670961363498058564963075599836128647586876783 : Int) * 200000000000000000000) * (((95367431640625 * 2 ^ 507 : Nat) : Int) : Int) = (59483095441979775577682013287405485418436161066217009819434403124132706626976340800041544458273317406508526266240096672551732261936937656655631517843585017573869710733 : Int) * 200000000000000000000 * ((5 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G032082E0AtanShifted.lo) = N3.frac (59483095441979775577682013287405485418436161066217009819434403124132706626976340800041544458273317406508526266240096672551732261936937656655631517843585017573869710733) (((95367431640625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G032082E0AtanPositive.lo = N3.frac (59483095441943384358002761463086483904547073280772305884829019011549426140056210956198817355350407529995233181938890991092513947457885262778028555433991754753231983219) (((95367431640625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_759403ab495fb5b2
  have hBridge46 : q11EdgeS002G032082E0AtanPositive.hi = N3.frac (59483095441979775577682013287405485418436161066217009819434403124132706626976340800041544458273317406508526266240096672551732261936937656655631517843585017573869710733) (((95367431640625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_50e4698cd26aed8e
  have hInt47 : (((95367431640625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95367431640625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95367431640624)
  have hInt48 : (((95367431640625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95367431640625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95367431640624)
  have hInt49 : (59483095441943384358002761463086483904547073280772305884829019011549426140056210956198817355350407529995233181938890991092513947457885262778028555433991754753231983219 : Int) * ((95367431640625 * 2 ^ 507 : Nat) : Int) = (59483095441943384358002761463086483904547073280772305884829019011549426140056210956198817355350407529995233181938890991092513947457885262778028555433991754753231983219 : Int) * ((95367431640625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G032082E0AtanShifted.hi) = q11EdgeS002G032082E0AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95367431640625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95367431640625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95367431640624)
  have hInt52 : (((95367431640625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95367431640625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95367431640624)
  have hInt53 : (59483095441979775577682013287405485418436161066217009819434403124132706626976340800041544458273317406508526266240096672551732261936937656655631517843585017573869710733 : Int) * ((95367431640625 * 2 ^ 507 : Nat) : Int) = (59483095441979775577682013287405485418436161066217009819434403124132706626976340800041544458273317406508526266240096672551732261936937656655631517843585017573869710733 : Int) * ((95367431640625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G032082E0AtanShifted.lo) = q11EdgeS002G032082E0AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G032082E0AtanValue_exact : atanI q11EdgeS002G032082E0AtanArgument = q11EdgeS002G032082E0AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G032082E0AtanArgument q11EdgeS002G032082E0AtanMagnitude q11EdgeS002G032082E0AtanPositive q11EdgeS002G032082E0AtanValue
    q11EdgeS002G032082E0AtanMagnitude_exact q11EdgeS002G032082E0AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G032082E0AtanArgument = N3.frac (12026380673951544146041) (990438774350000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (990438774350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 990438774349999999999 rfl
  have hInt7 : (0 : Int) * 990438774350000000000 ≤ (12026380673951544146041 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12026380673951544146041 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G032082E0AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G032082E0AtanPositive.lo = N3.frac (59483095441943384358002761463086483904547073280772305884829019011549426140056210956198817355350407529995233181938890991092513947457885262778028555433991754753231983219) (((95367431640625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_759403ab495fb5b2
  have hBridge10 : q11EdgeS002G032082E0AtanPositive.hi = N3.frac (59483095441979775577682013287405485418436161066217009819434403124132706626976340800041544458273317406508526266240096672551732261936937656655631517843585017573869710733) (((95367431640625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_50e4698cd26aed8e
  have hInt11 : 0 < ((95367431640625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95367431640625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95367431640624)
  have hInt12 : (1636761868998 : Int) * ((95367431640625 * 2 ^ 507 : Nat) : Int) ≤ (59483095441943384358002761463086483904547073280772305884829019011549426140056210956198817355350407529995233181938890991092513947457885262778028555433991754753231983219 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 36730392302141153973619458916949774872319520396733765481957863052929870318073464832986714318180729471270110821615197130266218530173513003212669695688683066067406290944 rfl
  have hInt13 : (59483095441943384358002761463086483904547073280772305884829019011549426140056210956198817355350407529995233181938890991092513947457885262778028555433991754753231983219 : Int) * 1099511627776 < ((1636761868998 : Int)+1) * ((95367431640625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 3227989141903546588064985624402753841262535829377865249039346030274887938819535104553203801031967759575673896738807642795515558521377048707844557111316933932593709055 rfl
  have hBridge14 : (rdn q11EdgeS002G032082E0AtanPositive.lo) = N3.frac (1636761868998) 1099511627776 := root129_rdn_cert (1636761868998 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95367431640625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95367431640625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95367431640624)
  have hInt16 : ((1636761869000 : Int)-1) * ((95367431640625 * 2 ^ 507 : Nat) : Int) < (59483095441979775577682013287405485418436161066217009819434403124132706626976340800041544458273317406508526266240096672551732261936937656655631517843585017573869710733 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 36784580044384631382737951598796429456802927346979876591132626505254953565974032769168121966646062662606576403865664270618451487831352659303783084891051971383088119807 rfl
  have hInt17 : (59483095441979775577682013287405485418436161066217009819434403124132706626976340800041544458273317406508526266240096672551732261936937656655631517843585017573869710733 : Int) * 1099511627776 ≤ (1636761869000 : Int) * ((95367431640625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 3173801399660069178946492942556099256779128879131754139864582577949804690918967168371796152566634568239208314488340502443282600863537392616731167908948028616911880192 rfl
  have hBridge18 : (rup q11EdgeS002G032082E0AtanPositive.hi) = N3.frac (1636761869000) 1099511627776 := root129_rup_cert (1636761869000 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G032082E0AtanValue.lo = N3.frac (818380934499) (549755813888) := rfl
  have hBridge20 : q11EdgeS002G032082E0AtanValue.hi = N3.frac (204595233625) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1636761868998 : Int) * 549755813888 = (818380934499 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G032082E0AtanPositive.lo) = q11EdgeS002G032082E0AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1636761869000 : Int) * 137438953472 = (204595233625 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G032082E0AtanPositive.hi) = q11EdgeS002G032082E0AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G032082E0 : EV := ⟨⟨((-5005249629 : Rat) / 549755813888), ((-5005249451 : Rat) / 549755813888)⟩, ⟨((1921044455987 : Rat) / 2199023255552), ((480261114071 : Rat) / 549755813888)⟩, ⟨((818380934499 : Rat) / 549755813888), ((204595233625 : Rat) / 137438953472)⟩⟩
theorem q11EdgeS002G032082E0AtU_exact : edge q11EdgeS002G032082E0U q11EdgeS002G032082Y = q11EdgeS002G032082E0 := by
  refine q11Edge082_exact q11EdgeS002G032082E0U q11EdgeS002G032082Y q11EdgeS002G032082E0LogArgument q11EdgeS002G032082E0AtanArgument q11EdgeS002G032082E0LogValue q11EdgeS002G032082E0AtanValue q11EdgeS002G032082E0
    q11EdgeS002G032082E0LogArgument_exact q11EdgeS002G032082E0AtanArgument_exact q11EdgeS002G032082E0LogValue_exact q11EdgeS002G032082E0AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G032082E0U = N3.frac (12026380673951544146041) (5037412290602236045000) := rfl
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
  have hInt18 : (0 : Int) * 5037412290602236045000 ≤ (12026380673951544146041 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12026380673951544146041 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G032082E0U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1007482458120447209 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1007482458120447208 rfl
  have hInt22 : (0 : Int) * 1007482458120447209 ≤ (198087754870000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 198087754870000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G032082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G032082E0LogValue.lo = N3.frac (1921044455987) (1099511627776) := rfl
  have hBridge25 : q11EdgeS002G032082E0LogValue.hi = N3.frac (480261114071) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1921044455987 : Int) * (2199023255552 : Int) = (1921044455987 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G032082E0LogValue.lo) = N3.frac (1921044455987) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (480261114071 : Int) * (549755813888 : Int) = (480261114071 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G032082E0LogValue.hi) = N3.frac (480261114071) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G032082E0AtanValue.lo = N3.frac (818380934499) (549755813888) := rfl
  have hBridge37 : q11EdgeS002G032082E0AtanValue.hi = N3.frac (204595233625) (137438953472) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1921044455987 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-277978799565 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G032082E0LogValue.lo) - (1 : Rat)) = N3.frac (-277978799565) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5037412290602236045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2215477354967557320473332154368000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (12026380673951544146041 : Int) * (-277978799565 : Int) * (2215477354967557320473332154368000 : Int) = (-668615772571353181338916045454433 : Int) * 5037412290602236045000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS002G032082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G032082E0LogValue.lo) - (1 : Rat))) = N3.frac (-668615772571353181338916045454433) (2215477354967557320473332154368000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1007482458120447209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4327104208921010391549476864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (198087754870000000 : Int) * (818380934499 : Int) * (4327104208921010391549476864 : Int) = (1266494077682183111407265625 : Int) * 1007482458120447209 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS002G032082Y * q11EdgeS002G032082E0AtanValue.lo) = N3.frac (1266494077682183111407265625) (4327104208921010391549476864) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2215477354967557320473332154368000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4327104208921010391549476864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (2215477354967557320473332154368000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-668615772571353181338916045454433 : Int) * 4327104208921010391549476864 + (1266494077682183111407265625 : Int) * 2215477354967557320473332154368000) * (2215477354967557320473332154368000 : Int) = (-20170804798075428298396045454433 : Int) * 2215477354967557320473332154368000 * 4327104208921010391549476864 := rfl
  have hBridge57 : ((q11EdgeS002G032082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G032082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS002G032082Y * q11EdgeS002G032082E0AtanValue.lo)) = N3.frac (-20170804798075428298396045454433) (2215477354967557320473332154368000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((480261114071 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-69494699817 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G032082E0LogValue.hi) - (1 : Rat)) = N3.frac (-69494699817) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5037412290602236045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2769346693709446650591665192960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (12026380673951544146041 : Int) * (-69494699817 : Int) * (2769346693709446650591665192960000 : Int) = (-835769714821232711632742903974497 : Int) * 5037412290602236045000 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS002G032082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G032082E0LogValue.hi) - (1 : Rat))) = N3.frac (-835769714821232711632742903974497) (2769346693709446650591665192960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1007482458120447209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1081776052230252597887369216 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (198087754870000000 : Int) * (204595233625 : Int) * (1081776052230252597887369216 : Int) = (316623519420932667998046875 : Int) * 1007482458120447209 * 137438953472 := rfl
  have hBridge72 : (q11EdgeS002G032082Y * q11EdgeS002G032082E0AtanValue.hi) = N3.frac (316623519420932667998046875) (1081776052230252597887369216) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2769346693709446650591665192960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1081776052230252597887369216 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2769346693709446650591665192960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-835769714821232711632742903974497 : Int) * 1081776052230252597887369216 + (316623519420932667998046875 : Int) * 2769346693709446650591665192960000) * (2769346693709446650591665192960000 : Int) = (-25213505103645081557742903974497 : Int) * 2769346693709446650591665192960000 * 1081776052230252597887369216 := rfl
  have hBridge77 : ((q11EdgeS002G032082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G032082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS002G032082Y * q11EdgeS002G032082E0AtanValue.hi)) = N3.frac (-25213505103645081557742903974497) (2769346693709446650591665192960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2215477354967557320473332154368000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-10010499258 : Int) * 2215477354967557320473332154368000 ≤ (-20170804798075428298396045454433 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 934670010272949952563491993812992 rfl
  have hInt80 : (-20170804798075428298396045454433 : Int) * 1099511627776 < ((-10010499258 : Int)+1) * 2215477354967557320473332154368000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1280807344694607367909840160555007 rfl
  have hBridge81 : (rdn ((q11EdgeS002G032082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G032082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS002G032082Y * q11EdgeS002G032082E0AtanValue.lo))) = N3.frac (-10010499258) 1099511627776 := root129_rdn_cert (-10010499258 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2769346693709446650591665192960000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-10010498902 : Int)-1) * 2769346693709446650591665192960000 < (-25213505103645081557742903974497 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 957805481954710629556906862051327 rfl
  have hInt84 : (-25213505103645081557742903974497 : Int) * 1099511627776 ≤ (-10010498902 : Int) * 2769346693709446650591665192960000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1811541211754736021034758330908672 rfl
  have hBridge85 : (rup ((q11EdgeS002G032082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G032082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS002G032082Y * q11EdgeS002G032082E0AtanValue.hi))) = N3.frac (-10010498902) 1099511627776 := root129_rup_cert (-10010498902 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G032082E0.g.lo = N3.frac (-5005249629) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-10010499258 : Int) * 549755813888 = (-5005249629 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G032082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G032082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS002G032082Y * q11EdgeS002G032082E0AtanValue.lo))) = q11EdgeS002G032082E0.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G032082E0.g.hi = N3.frac (-5005249451) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-10010498902 : Int) * 549755813888 = (-5005249451 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G032082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G032082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS002G032082Y * q11EdgeS002G032082E0AtanValue.hi))) = q11EdgeS002G032082E0.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G032082E0.l.lo = N3.frac (1921044455987) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1921044455987 : Int) * 2199023255552 = (1921044455987 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G032082E0LogValue.lo) = q11EdgeS002G032082E0.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G032082E0.l.hi = N3.frac (480261114071) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (480261114071 : Int) * 549755813888 = (480261114071 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G032082E0LogValue.hi) = q11EdgeS002G032082E0.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G032082E0.a.lo = N3.frac (818380934499) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (818380934499 : Int) * 549755813888 = (818380934499 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS002G032082E0AtanValue.lo = q11EdgeS002G032082E0.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G032082E0.a.hi = N3.frac (204595233625) (137438953472) := rfl
  have hInt112 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (204595233625 : Int) * 137438953472 = (204595233625 : Int) * 137438953472 := rfl
  have hBridge115 : q11EdgeS002G032082E0AtanValue.hi = q11EdgeS002G032082E0.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G032082E0_exact : edge (q11EdgeS002G032082X) q11EdgeS002G032082Y = q11EdgeS002G032082E0 := by
  rw [q11EdgeS002G032082E0U_exact]
  exact q11EdgeS002G032082E0AtU_exact

end Li2Lean.P0.Q11Data
end
