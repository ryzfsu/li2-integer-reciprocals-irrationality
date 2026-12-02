/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S002G022.Coordinates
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
def q11EdgeS002G022082E0U : Rat := ((12027339209819199267089 : Rat) / 5031030560458060805000)
def q11EdgeS002G022082E0LogArgument : Rat := ((145470525278544903949260773424401154758533921 : Rat) / 25311268500262949416796221301077248025000000)
def q11EdgeS002G022082E0AtanArgument : Rat := ((12027339209819199267089 : Rat) / 902018187450000000000)
theorem q11EdgeS002G022082E0U_exact : q11EdgeS002G022082X = q11EdgeS002G022082E0U := by
  have hBridge1 : q11EdgeS002G022082X = N3.frac (12027339209819199267089) (5031030560458060805000) := rfl
  have hBridge2 : q11EdgeS002G022082E0U = N3.frac (12027339209819199267089) (5031030560458060805000) := rfl
  have hInt3 : (5031030560458060805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5031030560458060805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (12027339209819199267089 : Int) * 5031030560458060805000 = (12027339209819199267089 : Int) * 5031030560458060805000 := rfl
  have hBridge6 : q11EdgeS002G022082X = q11EdgeS002G022082E0U := by simpa only [hBridge1, hBridge2] using N3.eq hInt3 hInt4 hInt5
  exact hBridge6
theorem q11EdgeS002G022082E0LogArgument_exact : q11EdgeS002G022082E0U ^ 2 + q11EdgeS002G022082Y ^ 2 = q11EdgeS002G022082E0LogArgument := by
  have hBridge1 : q11EdgeS002G022082E0U = N3.frac (12027339209819199267089) (5031030560458060805000) := rfl
  have hInt2 : (5031030560458060805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5031030560458060805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25311268500262949416796221301077248025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (12027339209819199267089 : Int) * (12027339209819199267089 : Int) * (25311268500262949416796221301077248025000000 : Int) = (144656888468054320611758273424401154758533921 : Int) * 5031030560458060805000 * 5031030560458060805000 := rfl
  have hBridge6 : (q11EdgeS002G022082E0U * q11EdgeS002G022082E0U) = N3.frac (144656888468054320611758273424401154758533921) (25311268500262949416796221301077248025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G022082E0U ^ 2) = (q11EdgeS002G022082E0U * q11EdgeS002G022082E0U) := pow_two q11EdgeS002G022082E0U
  have hBridge8 : (q11EdgeS002G022082E0U ^ 2) = N3.frac (144656888468054320611758273424401154758533921) (25311268500262949416796221301077248025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G022082Y = N3.frac (180403637490000000) (1006206112091612161) := rfl
  have hInt10 : (1006206112091612161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1006206112091612161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1012450740010517976671848852043089921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (180403637490000000 : Int) * (180403637490000000 : Int) * (1012450740010517976671848852043089921 : Int) = (32545472419623333500100000000000000 : Int) * 1006206112091612161 * 1006206112091612161 := rfl
  have hBridge14 : (q11EdgeS002G022082Y * q11EdgeS002G022082Y) = N3.frac (32545472419623333500100000000000000) (1012450740010517976671848852043089921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G022082Y ^ 2) = (q11EdgeS002G022082Y * q11EdgeS002G022082Y) := pow_two q11EdgeS002G022082Y
  have hBridge16 : (q11EdgeS002G022082Y ^ 2) = N3.frac (32545472419623333500100000000000000) (1012450740010517976671848852043089921) := hBridge15.trans hBridge14
  have hInt17 : (25311268500262949416796221301077248025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1012450740010517976671848852043089921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25311268500262949416796221301077248025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((144656888468054320611758273424401154758533921 : Int) * 1012450740010517976671848852043089921 + (32545472419623333500100000000000000 : Int) * 25311268500262949416796221301077248025000000) * (25311268500262949416796221301077248025000000 : Int) = (145470525278544903949260773424401154758533921 : Int) * 25311268500262949416796221301077248025000000 * 1012450740010517976671848852043089921 := rfl
  have hBridge21 : ((q11EdgeS002G022082E0U ^ 2) + (q11EdgeS002G022082Y ^ 2)) = N3.frac (145470525278544903949260773424401154758533921) (25311268500262949416796221301077248025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G022082E0LogArgument = N3.frac (145470525278544903949260773424401154758533921) (25311268500262949416796221301077248025000000) := rfl
  have hInt23 : (25311268500262949416796221301077248025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25311268500262949416796221301077248025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (145470525278544903949260773424401154758533921 : Int) * 25311268500262949416796221301077248025000000 = (145470525278544903949260773424401154758533921 : Int) * 25311268500262949416796221301077248025000000 := rfl
  have hBridge26 : ((q11EdgeS002G022082E0U ^ 2) + (q11EdgeS002G022082Y ^ 2)) = q11EdgeS002G022082E0LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G022082E0AtanArgument_exact : q11EdgeS002G022082E0U / q11EdgeS002G022082Y = q11EdgeS002G022082E0AtanArgument := by
  have hBridge1 : q11EdgeS002G022082E0U = N3.frac (12027339209819199267089) (5031030560458060805000) := rfl
  have hBridge2 : q11EdgeS002G022082Y = N3.frac (180403637490000000) (1006206112091612161) := rfl
  have hInt3 : (5031030560458060805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1006206112091612161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (902018187450000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (180403637490000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (12027339209819199267089 : Int) * 1006206112091612161 * (902018187450000000000 : Int) = (12027339209819199267089 : Int) * 5031030560458060805000 * (180403637490000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G022082E0U / q11EdgeS002G022082Y) = N3.frac (12027339209819199267089) (902018187450000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G022082E0AtanArgument = N3.frac (12027339209819199267089) (902018187450000000000) := rfl
  have hInt10 : (902018187450000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (902018187450000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12027339209819199267089 : Int) * 902018187450000000000 = (12027339209819199267089 : Int) * 902018187450000000000 := rfl
  have hBridge13 : (q11EdgeS002G022082E0U / q11EdgeS002G022082Y) = q11EdgeS002G022082E0AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G022082E0LogK : Int := 3
def q11EdgeS002G022082E0LogDown : Rat := ((789897857355 : Rat) / 1099511627776)
def q11EdgeS002G022082E0LogUp : Rat := ((197474464339 : Rat) / 274877906944)
def q11EdgeS002G022082E0LogY : Rat := ((-309613770421 : Rat) / 1889409485131)
theorem q11EdgeS002G022082E0LogK_exact : logRed q11EdgeS002G022082E0LogArgument = q11EdgeS002G022082E0LogK := by
  have hBridge1 : q11EdgeS002G022082E0LogArgument = N3.frac (145470525278544903949260773424401154758533921) (25311268500262949416796221301077248025000000) := rfl
  have hInt2 : (25311268500262949416796221301077248025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-5736390899861225825828563201479440130495519 : Int) * 145470525278544903949260773424401154758533921 + (32968549063323647311286663139346385063480788 : Int) * 25311268500262949416796221301077248025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G022082E0LogArgument.num = (145470525278544903949260773424401154758533921 : Int) ∧ q11EdgeS002G022082E0LogArgument.den = (25311268500262949416796221301077248025000000 : Nat) := N3.canonical hInt2 (-5736390899861225825828563201479440130495519) (32968549063323647311286663139346385063480788) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 146 ≤ 145470525278544903949260773424401154758533921 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (145470525278544903949260773424401154758533921 : Nat) < 2 ^ (146 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 145470525278544903949260773424401154758533921 = 146 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25311268500262949416796221301077248025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25311268500262949416796221301077248025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25311268500262949416796221301077248025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (25311268500262949416796221301077248025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (101245074001051797667184885204308992100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (145470525278544903949260773424401154758533921 : Int) * 1 * (101245074001051797667184885204308992100000000 : Int) = (145470525278544903949260773424401154758533921 : Int) * 25311268500262949416796221301077248025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS002G022082E0LogArgument / pow2z (2 : Int)) = N3.frac (145470525278544903949260773424401154758533921) (101245074001051797667184885204308992100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (101245074001051797667184885204308992100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 101245074001051797667184885204308992099999999 rfl
  have hInt41 : (4 : Int) * 101245074001051797667184885204308992100000000 < (145470525278544903949260773424401154758533921 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 31431279831427521179042779455967495875601762 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS002G022082E0LogArgument / pow2z (2 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (146 : Int) - 144 = 2 := rfl
  have he : (Nat.log2 q11EdgeS002G022082E0LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G022082E0LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 145470525278544903949260773424401154758533921 : Int) - (Nat.log2 25311268500262949416796221301077248025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS002G022082E0LogArgument (2) he hBridge42
theorem q11EdgeS002G022082E0LogDown_exact : rdn (q11EdgeS002G022082E0LogArgument / pow2z q11EdgeS002G022082E0LogK) = q11EdgeS002G022082E0LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G022082E0LogK = pow2z (3 : Int) := by simp only [q11EdgeS002G022082E0LogK]
  have hBridge8 : pow2z q11EdgeS002G022082E0LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G022082E0LogArgument = N3.frac (145470525278544903949260773424401154758533921) (25311268500262949416796221301077248025000000) := rfl
  have hInt10 : (25311268500262949416796221301077248025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (202490148002103595334369770408617984200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (145470525278544903949260773424401154758533921 : Int) * 1 * (202490148002103595334369770408617984200000000 : Int) = (145470525278544903949260773424401154758533921 : Int) * 25311268500262949416796221301077248025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS002G022082E0LogArgument / pow2z q11EdgeS002G022082E0LogK) = N3.frac (145470525278544903949260773424401154758533921) (202490148002103595334369770408617984200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (202490148002103595334369770408617984200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (789897857355 : Int) * 202490148002103595334369770408617984200000000 ≤ (145470525278544903949260773424401154758533921 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 84199162600627464717406800270475915021789696 rfl
  have hInt18 : (145470525278544903949260773424401154758533921 : Int) * 1099511627776 < ((789897857355 : Int)+1) * 202490148002103595334369770408617984200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 118290985401476130616962970138142069178210303 rfl
  have hBridge19 : (rdn (q11EdgeS002G022082E0LogArgument / pow2z q11EdgeS002G022082E0LogK)) = N3.frac (789897857355) 1099511627776 := root129_rdn_cert (789897857355 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G022082E0LogDown = N3.frac (789897857355) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (789897857355 : Int) * 1099511627776 = (789897857355 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G022082E0LogArgument / pow2z q11EdgeS002G022082E0LogK)) = q11EdgeS002G022082E0LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G022082E0LogUp_exact : rup (q11EdgeS002G022082E0LogArgument / pow2z q11EdgeS002G022082E0LogK) = q11EdgeS002G022082E0LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G022082E0LogK = pow2z (3 : Int) := by simp only [q11EdgeS002G022082E0LogK]
  have hBridge8 : pow2z q11EdgeS002G022082E0LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G022082E0LogArgument = N3.frac (145470525278544903949260773424401154758533921) (25311268500262949416796221301077248025000000) := rfl
  have hInt10 : (25311268500262949416796221301077248025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (202490148002103595334369770408617984200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (145470525278544903949260773424401154758533921 : Int) * 1 * (202490148002103595334369770408617984200000000 : Int) = (145470525278544903949260773424401154758533921 : Int) * 25311268500262949416796221301077248025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS002G022082E0LogArgument / pow2z q11EdgeS002G022082E0LogK) = N3.frac (145470525278544903949260773424401154758533921) (202490148002103595334369770408617984200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (202490148002103595334369770408617984200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((789897857356 : Int)-1) * 202490148002103595334369770408617984200000000 < (145470525278544903949260773424401154758533921 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 84199162600627464717406800270475915021789695 rfl
  have hInt18 : (145470525278544903949260773424401154758533921 : Int) * 1099511627776 ≤ (789897857356 : Int) * 202490148002103595334369770408617984200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 118290985401476130616962970138142069178210304 rfl
  have hBridge19 : (rup (q11EdgeS002G022082E0LogArgument / pow2z q11EdgeS002G022082E0LogK)) = N3.frac (789897857356) 1099511627776 := root129_rup_cert (789897857356 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G022082E0LogUp = N3.frac (197474464339) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (789897857356 : Int) * 274877906944 = (197474464339 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G022082E0LogArgument / pow2z q11EdgeS002G022082E0LogK)) = q11EdgeS002G022082E0LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G022082E0LogY_exact : logCoordinate q11EdgeS002G022082E0LogDown = q11EdgeS002G022082E0LogY := by
  have hBridge1 : q11EdgeS002G022082E0LogDown = N3.frac (789897857355) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((789897857355 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-309613770421 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS002G022082E0LogDown - (1 : Rat)) = N3.frac (-309613770421) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((789897857355 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1889409485131 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS002G022082E0LogDown + (1 : Rat)) = N3.frac (1889409485131) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1889409485131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1889409485131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-309613770421 : Int) * 1099511627776 * (1889409485131 : Int) = (-309613770421 : Int) * 1099511627776 * (1889409485131 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G022082E0LogDown - (1 : Rat)) / (q11EdgeS002G022082E0LogDown + (1 : Rat))) = N3.frac (-309613770421) (1889409485131) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G022082E0LogDown = ((q11EdgeS002G022082E0LogDown - (1 : Rat)) / (q11EdgeS002G022082E0LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G022082E0LogDown = N3.frac (-309613770421) (1889409485131) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G022082E0LogY = N3.frac (-309613770421) (1889409485131) := rfl
  have hInt23 : (1889409485131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1889409485131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-309613770421 : Int) * 1889409485131 = (-309613770421 : Int) * 1889409485131 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G022082E0LogDown = q11EdgeS002G022082E0LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G022082E0LogH0 : Rat := ((289600584502728641882268930506377898831629698525340140433494875460181127268323937102085976936733751207577170145140594069144084 : Rat) / 286989568613571558666248509898742788059247404230761802629519173618811575187385665894703228857126337910431685835566088473641495)
def q11EdgeS002G022082E0LogH1 : Rat := ((27237608819454271354776838461156474734889760572505856761416312386649292938687382164082655850129038629 : Rat) / 80392202830443610746370397741725974648172576351227386351080756651633128310726435194674591981304689295)
def q11EdgeS002G022082E0LogH2 : Rat := ((4592162757335066950524601896269305395242718431847913133186417493782545503904 : Rat) / 22519655704397469415770960624032290055102892513170707782312972184289644369095)
def q11EdgeS002G022082E0LogH3 : Rat := ((184083004971743536201074044793047608711124685504137 : Rat) / 1261651939340951313538894373736731854757489886952179)
def q11EdgeS002G022082E0LogH4 : Rat := ((40131296409041664861613940 : Rat) / 353416952047796060498628939)
def q11EdgeS002G022082E0LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G022082E0LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G022082E0LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G022082E0LogP1 : Rat := ((95860686834307694517241 : Rat) / 3569868202502990510087161)
def q11EdgeS002G022082E0LogP2 : Rat := ((9189271280345212559071651305325928172046252081 : Rat) / 12743958983241932459988832057946786411691817039921)
def q11EdgeS002G022082E0LogP3 : Rat := ((880889856440670128926733697697285198744424792661219814679186686628521 : Rat) / 45494253948277715991456486109156141525460388915496379358208024614726554281)
def q11EdgeS002G022082E0LogP4 : Rat := ((84442706663777342109264029315352923923394688055346534637315156695258642706425191118996830561 : Rat) / 162408490566552748982566460084294898279136517881267447173900518488147733961063505443787054507686241)
def q11EdgeS002G022082E0LogP5 : Rat := ((8094735858937667281302474467401866164580758787528841344421895647590018093276243322527939607516822424237675970202201 : Rat) / 579776906290043552861108100805540985978277584304569298241452875997599141792698314938794401731568359415013506738517350451801)
def q11EdgeS002G022082E0LogP6 : Rat := ((775966939180064429021733925558122279857002766834448973688785026775090327853463051875135564928614271033905839054132440723616786537850647441 : Rat) / 2069727142310382550385561081055278560151818525475684670027393099483659254471265415509682089462137818605450750157691993189441994540238026191239426961)
theorem q11EdgeS002G022082E0LogH6_exact : hsum (q11EdgeS002G022082E0LogY ^ 2) 6 0 = q11EdgeS002G022082E0LogH6 := by
  have hBridge1 : q11EdgeS002G022082E0LogY = N3.frac (-309613770421) (1889409485131) := rfl
  have hInt2 : (1889409485131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1889409485131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3569868202502990510087161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-309613770421 : Int) * (-309613770421 : Int) * (3569868202502990510087161 : Int) = (95860686834307694517241 : Int) * 1889409485131 * 1889409485131 := rfl
  have hBridge6 : (q11EdgeS002G022082E0LogY * q11EdgeS002G022082E0LogY) = N3.frac (95860686834307694517241) (3569868202502990510087161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G022082E0LogY ^ 2) = (q11EdgeS002G022082E0LogY * q11EdgeS002G022082E0LogY) := pow_two q11EdgeS002G022082E0LogY
  have hBridge8 : (q11EdgeS002G022082E0LogY ^ 2) = N3.frac (95860686834307694517241) (3569868202502990510087161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G022082E0LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G022082E0LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G022082E0LogH5_exact : hsum (q11EdgeS002G022082E0LogY ^ 2) 5 1 = q11EdgeS002G022082E0LogH5 := by
  have hBridge1 : q11EdgeS002G022082E0LogY = N3.frac (-309613770421) (1889409485131) := rfl
  have hInt2 : (1889409485131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1889409485131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3569868202502990510087161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-309613770421 : Int) * (-309613770421 : Int) * (3569868202502990510087161 : Int) = (95860686834307694517241 : Int) * 1889409485131 * 1889409485131 := rfl
  have hBridge6 : (q11EdgeS002G022082E0LogY * q11EdgeS002G022082E0LogY) = N3.frac (95860686834307694517241) (3569868202502990510087161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G022082E0LogY ^ 2) = (q11EdgeS002G022082E0LogY * q11EdgeS002G022082E0LogY) := pow_two q11EdgeS002G022082E0LogY
  have hBridge8 : (q11EdgeS002G022082E0LogY ^ 2) = N3.frac (95860686834307694517241) (3569868202502990510087161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G022082E0LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G022082E0LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3569868202502990510087161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (95860686834307694517241 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3569868202502990510087161 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G022082E0LogY ^ 2) * q11EdgeS002G022082E0LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G022082E0LogY ^ 2) * q11EdgeS002G022082E0LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G022082E0LogY ^ 2) * q11EdgeS002G022082E0LogH6)) = q11EdgeS002G022082E0LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G022082E0LogY ^ 2) 5 0 q11EdgeS002G022082E0LogH6 q11EdgeS002G022082E0LogH5 q11EdgeS002G022082E0LogH6_exact hBridge32
theorem q11EdgeS002G022082E0LogH4_exact : hsum (q11EdgeS002G022082E0LogY ^ 2) 4 2 = q11EdgeS002G022082E0LogH4 := by
  have hBridge1 : q11EdgeS002G022082E0LogY = N3.frac (-309613770421) (1889409485131) := rfl
  have hInt2 : (1889409485131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1889409485131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3569868202502990510087161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-309613770421 : Int) * (-309613770421 : Int) * (3569868202502990510087161 : Int) = (95860686834307694517241 : Int) * 1889409485131 * 1889409485131 := rfl
  have hBridge6 : (q11EdgeS002G022082E0LogY * q11EdgeS002G022082E0LogY) = N3.frac (95860686834307694517241) (3569868202502990510087161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G022082E0LogY ^ 2) = (q11EdgeS002G022082E0LogY * q11EdgeS002G022082E0LogY) := pow_two q11EdgeS002G022082E0LogY
  have hBridge8 : (q11EdgeS002G022082E0LogY ^ 2) = N3.frac (95860686834307694517241) (3569868202502990510087161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G022082E0LogH4 = N3.frac (40131296409041664861613940) (353416952047796060498628939) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G022082E0LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3569868202502990510087161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (39268550227532895610958771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (95860686834307694517241 : Int) * (1 : Int) * (39268550227532895610958771 : Int) = (95860686834307694517241 : Int) * 3569868202502990510087161 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G022082E0LogY ^ 2) * q11EdgeS002G022082E0LogH5) = N3.frac (95860686834307694517241) (39268550227532895610958771) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (39268550227532895610958771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (353416952047796060498628939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 39268550227532895610958771 + (95860686834307694517241 : Int) * 9) * (353416952047796060498628939 : Int) = (40131296409041664861613940 : Int) * 9 * 39268550227532895610958771 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G022082E0LogY ^ 2) * q11EdgeS002G022082E0LogH5)) = N3.frac (40131296409041664861613940) (353416952047796060498628939) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (353416952047796060498628939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (353416952047796060498628939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (40131296409041664861613940 : Int) * 353416952047796060498628939 = (40131296409041664861613940 : Int) * 353416952047796060498628939 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G022082E0LogY ^ 2) * q11EdgeS002G022082E0LogH5)) = q11EdgeS002G022082E0LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G022082E0LogY ^ 2) 4 1 q11EdgeS002G022082E0LogH5 q11EdgeS002G022082E0LogH4 q11EdgeS002G022082E0LogH5_exact hBridge32
theorem q11EdgeS002G022082E0LogH3_exact : hsum (q11EdgeS002G022082E0LogY ^ 2) 3 3 = q11EdgeS002G022082E0LogH3 := by
  have hBridge1 : q11EdgeS002G022082E0LogY = N3.frac (-309613770421) (1889409485131) := rfl
  have hInt2 : (1889409485131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1889409485131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3569868202502990510087161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-309613770421 : Int) * (-309613770421 : Int) * (3569868202502990510087161 : Int) = (95860686834307694517241 : Int) * 1889409485131 * 1889409485131 := rfl
  have hBridge6 : (q11EdgeS002G022082E0LogY * q11EdgeS002G022082E0LogY) = N3.frac (95860686834307694517241) (3569868202502990510087161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G022082E0LogY ^ 2) = (q11EdgeS002G022082E0LogY * q11EdgeS002G022082E0LogY) := pow_two q11EdgeS002G022082E0LogY
  have hBridge8 : (q11EdgeS002G022082E0LogY ^ 2) = N3.frac (95860686834307694517241) (3569868202502990510087161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G022082E0LogH3 = N3.frac (184083004971743536201074044793047608711124685504137) (1261651939340951313538894373736731854757489886952179) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G022082E0LogH4 = N3.frac (40131296409041664861613940) (353416952047796060498628939) := rfl
  have hInt19 : (3569868202502990510087161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (353416952047796060498628939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1261651939340951313538894373736731854757489886952179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (95860686834307694517241 : Int) * (40131296409041664861613940 : Int) * (1261651939340951313538894373736731854757489886952179 : Int) = (3847013637321919981231991402085915174340415939540 : Int) * 3569868202502990510087161 * 353416952047796060498628939 := rfl
  have hBridge23 : ((q11EdgeS002G022082E0LogY ^ 2) * q11EdgeS002G022082E0LogH4) = N3.frac (3847013637321919981231991402085915174340415939540) (1261651939340951313538894373736731854757489886952179) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1261651939340951313538894373736731854757489886952179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1261651939340951313538894373736731854757489886952179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1261651939340951313538894373736731854757489886952179 + (3847013637321919981231991402085915174340415939540 : Int) * 7) * (1261651939340951313538894373736731854757489886952179 : Int) = (184083004971743536201074044793047608711124685504137 : Int) * 7 * 1261651939340951313538894373736731854757489886952179 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G022082E0LogY ^ 2) * q11EdgeS002G022082E0LogH4)) = N3.frac (184083004971743536201074044793047608711124685504137) (1261651939340951313538894373736731854757489886952179) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1261651939340951313538894373736731854757489886952179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1261651939340951313538894373736731854757489886952179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (184083004971743536201074044793047608711124685504137 : Int) * 1261651939340951313538894373736731854757489886952179 = (184083004971743536201074044793047608711124685504137 : Int) * 1261651939340951313538894373736731854757489886952179 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G022082E0LogY ^ 2) * q11EdgeS002G022082E0LogH4)) = q11EdgeS002G022082E0LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G022082E0LogY ^ 2) 3 2 q11EdgeS002G022082E0LogH4 q11EdgeS002G022082E0LogH3 q11EdgeS002G022082E0LogH4_exact hBridge32
theorem q11EdgeS002G022082E0LogH2_exact : hsum (q11EdgeS002G022082E0LogY ^ 2) 2 4 = q11EdgeS002G022082E0LogH2 := by
  have hBridge1 : q11EdgeS002G022082E0LogY = N3.frac (-309613770421) (1889409485131) := rfl
  have hInt2 : (1889409485131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1889409485131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3569868202502990510087161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-309613770421 : Int) * (-309613770421 : Int) * (3569868202502990510087161 : Int) = (95860686834307694517241 : Int) * 1889409485131 * 1889409485131 := rfl
  have hBridge6 : (q11EdgeS002G022082E0LogY * q11EdgeS002G022082E0LogY) = N3.frac (95860686834307694517241) (3569868202502990510087161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G022082E0LogY ^ 2) = (q11EdgeS002G022082E0LogY * q11EdgeS002G022082E0LogY) := pow_two q11EdgeS002G022082E0LogY
  have hBridge8 : (q11EdgeS002G022082E0LogY ^ 2) = N3.frac (95860686834307694517241) (3569868202502990510087161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G022082E0LogH2 = N3.frac (4592162757335066950524601896269305395242718431847913133186417493782545503904) (22519655704397469415770960624032290055102892513170707782312972184289644369095) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G022082E0LogH3 = N3.frac (184083004971743536201074044793047608711124685504137) (1261651939340951313538894373736731854757489886952179) := rfl
  have hInt19 : (3569868202502990510087161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1261651939340951313538894373736731854757489886952179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4503931140879493883154192124806458011020578502634141556462594436857928873819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (95860686834307694517241 : Int) * (184083004971743536201074044793047608711124685504137 : Int) * (4503931140879493883154192124806458011020578502634141556462594436857928873819 : Int) = (17646323291114613474081954292569476844427985842754315344764611384923326017 : Int) * 3569868202502990510087161 * 1261651939340951313538894373736731854757489886952179 := rfl
  have hBridge23 : ((q11EdgeS002G022082E0LogY ^ 2) * q11EdgeS002G022082E0LogH3) = N3.frac (17646323291114613474081954292569476844427985842754315344764611384923326017) (4503931140879493883154192124806458011020578502634141556462594436857928873819) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4503931140879493883154192124806458011020578502634141556462594436857928873819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (22519655704397469415770960624032290055102892513170707782312972184289644369095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4503931140879493883154192124806458011020578502634141556462594436857928873819 + (17646323291114613474081954292569476844427985842754315344764611384923326017 : Int) * 5) * (22519655704397469415770960624032290055102892513170707782312972184289644369095 : Int) = (4592162757335066950524601896269305395242718431847913133186417493782545503904 : Int) * 5 * 4503931140879493883154192124806458011020578502634141556462594436857928873819 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G022082E0LogY ^ 2) * q11EdgeS002G022082E0LogH3)) = N3.frac (4592162757335066950524601896269305395242718431847913133186417493782545503904) (22519655704397469415770960624032290055102892513170707782312972184289644369095) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (22519655704397469415770960624032290055102892513170707782312972184289644369095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (22519655704397469415770960624032290055102892513170707782312972184289644369095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4592162757335066950524601896269305395242718431847913133186417493782545503904 : Int) * 22519655704397469415770960624032290055102892513170707782312972184289644369095 = (4592162757335066950524601896269305395242718431847913133186417493782545503904 : Int) * 22519655704397469415770960624032290055102892513170707782312972184289644369095 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G022082E0LogY ^ 2) * q11EdgeS002G022082E0LogH3)) = q11EdgeS002G022082E0LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G022082E0LogY ^ 2) 2 3 q11EdgeS002G022082E0LogH3 q11EdgeS002G022082E0LogH2 q11EdgeS002G022082E0LogH3_exact hBridge32
theorem q11EdgeS002G022082E0LogH1_exact : hsum (q11EdgeS002G022082E0LogY ^ 2) 1 5 = q11EdgeS002G022082E0LogH1 := by
  have hBridge1 : q11EdgeS002G022082E0LogY = N3.frac (-309613770421) (1889409485131) := rfl
  have hInt2 : (1889409485131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1889409485131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3569868202502990510087161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-309613770421 : Int) * (-309613770421 : Int) * (3569868202502990510087161 : Int) = (95860686834307694517241 : Int) * 1889409485131 * 1889409485131 := rfl
  have hBridge6 : (q11EdgeS002G022082E0LogY * q11EdgeS002G022082E0LogY) = N3.frac (95860686834307694517241) (3569868202502990510087161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G022082E0LogY ^ 2) = (q11EdgeS002G022082E0LogY * q11EdgeS002G022082E0LogY) := pow_two q11EdgeS002G022082E0LogY
  have hBridge8 : (q11EdgeS002G022082E0LogY ^ 2) = N3.frac (95860686834307694517241) (3569868202502990510087161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G022082E0LogH1 = N3.frac (27237608819454271354776838461156474734889760572505856761416312386649292938687382164082655850129038629) (80392202830443610746370397741725974648172576351227386351080756651633128310726435194674591981304689295) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G022082E0LogH2 = N3.frac (4592162757335066950524601896269305395242718431847913133186417493782545503904) (22519655704397469415770960624032290055102892513170707782312972184289644369095) := rfl
  have hInt19 : (3569868202502990510087161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (22519655704397469415770960624032290055102892513170707782312972184289644369095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (80392202830443610746370397741725974648172576351227386351080756651633128310726435194674591981304689295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (95860686834307694517241 : Int) * (4592162757335066950524601896269305395242718431847913133186417493782545503904 : Int) * (80392202830443610746370397741725974648172576351227386351080756651633128310726435194674591981304689295 : Int) = (440207875973067772653372547247816518832235122096727977722726836104916835111903765857791856360808864 : Int) * 3569868202502990510087161 * 22519655704397469415770960624032290055102892513170707782312972184289644369095 := rfl
  have hBridge23 : ((q11EdgeS002G022082E0LogY ^ 2) * q11EdgeS002G022082E0LogH2) = N3.frac (440207875973067772653372547247816518832235122096727977722726836104916835111903765857791856360808864) (80392202830443610746370397741725974648172576351227386351080756651633128310726435194674591981304689295) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (80392202830443610746370397741725974648172576351227386351080756651633128310726435194674591981304689295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (80392202830443610746370397741725974648172576351227386351080756651633128310726435194674591981304689295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 80392202830443610746370397741725974648172576351227386351080756651633128310726435194674591981304689295 + (440207875973067772653372547247816518832235122096727977722726836104916835111903765857791856360808864 : Int) * 3) * (80392202830443610746370397741725974648172576351227386351080756651633128310726435194674591981304689295 : Int) = (27237608819454271354776838461156474734889760572505856761416312386649292938687382164082655850129038629 : Int) * 3 * 80392202830443610746370397741725974648172576351227386351080756651633128310726435194674591981304689295 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G022082E0LogY ^ 2) * q11EdgeS002G022082E0LogH2)) = N3.frac (27237608819454271354776838461156474734889760572505856761416312386649292938687382164082655850129038629) (80392202830443610746370397741725974648172576351227386351080756651633128310726435194674591981304689295) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (80392202830443610746370397741725974648172576351227386351080756651633128310726435194674591981304689295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (80392202830443610746370397741725974648172576351227386351080756651633128310726435194674591981304689295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (27237608819454271354776838461156474734889760572505856761416312386649292938687382164082655850129038629 : Int) * 80392202830443610746370397741725974648172576351227386351080756651633128310726435194674591981304689295 = (27237608819454271354776838461156474734889760572505856761416312386649292938687382164082655850129038629 : Int) * 80392202830443610746370397741725974648172576351227386351080756651633128310726435194674591981304689295 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G022082E0LogY ^ 2) * q11EdgeS002G022082E0LogH2)) = q11EdgeS002G022082E0LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G022082E0LogY ^ 2) 1 4 q11EdgeS002G022082E0LogH2 q11EdgeS002G022082E0LogH1 q11EdgeS002G022082E0LogH2_exact hBridge32
theorem q11EdgeS002G022082E0LogH0_exact : hsum (q11EdgeS002G022082E0LogY ^ 2) 0 6 = q11EdgeS002G022082E0LogH0 := by
  have hBridge1 : q11EdgeS002G022082E0LogY = N3.frac (-309613770421) (1889409485131) := rfl
  have hInt2 : (1889409485131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1889409485131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3569868202502990510087161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-309613770421 : Int) * (-309613770421 : Int) * (3569868202502990510087161 : Int) = (95860686834307694517241 : Int) * 1889409485131 * 1889409485131 := rfl
  have hBridge6 : (q11EdgeS002G022082E0LogY * q11EdgeS002G022082E0LogY) = N3.frac (95860686834307694517241) (3569868202502990510087161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G022082E0LogY ^ 2) = (q11EdgeS002G022082E0LogY * q11EdgeS002G022082E0LogY) := pow_two q11EdgeS002G022082E0LogY
  have hBridge8 : (q11EdgeS002G022082E0LogY ^ 2) = N3.frac (95860686834307694517241) (3569868202502990510087161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G022082E0LogH0 = N3.frac (289600584502728641882268930506377898831629698525340140433494875460181127268323937102085976936733751207577170145140594069144084) (286989568613571558666248509898742788059247404230761802629519173618811575187385665894703228857126337910431685835566088473641495) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G022082E0LogH1 = N3.frac (27237608819454271354776838461156474734889760572505856761416312386649292938687382164082655850129038629) (80392202830443610746370397741725974648172576351227386351080756651633128310726435194674591981304689295) := rfl
  have hInt19 : (3569868202502990510087161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (80392202830443610746370397741725974648172576351227386351080756651633128310726435194674591981304689295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (286989568613571558666248509898742788059247404230761802629519173618811575187385665894703228857126337910431685835566088473641495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (95860686834307694517241 : Int) * (27237608819454271354776838461156474734889760572505856761416312386649292938687382164082655850129038629 : Int) * (286989568613571558666248509898742788059247404230761802629519173618811575187385665894703228857126337910431685835566088473641495 : Int) = (2611015889157083216020420607635110772382294294578337803975701841369552080938271207382748079607413297145484309574505595502589 : Int) * 3569868202502990510087161 * 80392202830443610746370397741725974648172576351227386351080756651633128310726435194674591981304689295 := rfl
  have hBridge23 : ((q11EdgeS002G022082E0LogY ^ 2) * q11EdgeS002G022082E0LogH1) = N3.frac (2611015889157083216020420607635110772382294294578337803975701841369552080938271207382748079607413297145484309574505595502589) (286989568613571558666248509898742788059247404230761802629519173618811575187385665894703228857126337910431685835566088473641495) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (286989568613571558666248509898742788059247404230761802629519173618811575187385665894703228857126337910431685835566088473641495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (286989568613571558666248509898742788059247404230761802629519173618811575187385665894703228857126337910431685835566088473641495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 286989568613571558666248509898742788059247404230761802629519173618811575187385665894703228857126337910431685835566088473641495 + (2611015889157083216020420607635110772382294294578337803975701841369552080938271207382748079607413297145484309574505595502589 : Int) * 1) * (286989568613571558666248509898742788059247404230761802629519173618811575187385665894703228857126337910431685835566088473641495 : Int) = (289600584502728641882268930506377898831629698525340140433494875460181127268323937102085976936733751207577170145140594069144084 : Int) * 1 * 286989568613571558666248509898742788059247404230761802629519173618811575187385665894703228857126337910431685835566088473641495 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G022082E0LogY ^ 2) * q11EdgeS002G022082E0LogH1)) = N3.frac (289600584502728641882268930506377898831629698525340140433494875460181127268323937102085976936733751207577170145140594069144084) (286989568613571558666248509898742788059247404230761802629519173618811575187385665894703228857126337910431685835566088473641495) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (286989568613571558666248509898742788059247404230761802629519173618811575187385665894703228857126337910431685835566088473641495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (286989568613571558666248509898742788059247404230761802629519173618811575187385665894703228857126337910431685835566088473641495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (289600584502728641882268930506377898831629698525340140433494875460181127268323937102085976936733751207577170145140594069144084 : Int) * 286989568613571558666248509898742788059247404230761802629519173618811575187385665894703228857126337910431685835566088473641495 = (289600584502728641882268930506377898831629698525340140433494875460181127268323937102085976936733751207577170145140594069144084 : Int) * 286989568613571558666248509898742788059247404230761802629519173618811575187385665894703228857126337910431685835566088473641495 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G022082E0LogY ^ 2) * q11EdgeS002G022082E0LogH1)) = q11EdgeS002G022082E0LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G022082E0LogY ^ 2) 0 5 q11EdgeS002G022082E0LogH1 q11EdgeS002G022082E0LogH0 q11EdgeS002G022082E0LogH1_exact hBridge32
theorem q11EdgeS002G022082E0LogP0_exact : (q11EdgeS002G022082E0LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G022082E0LogP0 := by
  have hBridge1 : q11EdgeS002G022082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G022082E0LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G022082E0LogP1_exact : (q11EdgeS002G022082E0LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G022082E0LogP1 := by
  have hBridge1 : q11EdgeS002G022082E0LogP1 = N3.frac (95860686834307694517241) (3569868202502990510087161) := rfl
  have hBridge2 : q11EdgeS002G022082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G022082E0LogY = N3.frac (-309613770421) (1889409485131) := rfl
  have hInt4 : (1889409485131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1889409485131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3569868202502990510087161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-309613770421 : Int) * (-309613770421 : Int) * (3569868202502990510087161 : Int) = (95860686834307694517241 : Int) * 1889409485131 * 1889409485131 := rfl
  have hBridge8 : (q11EdgeS002G022082E0LogY * q11EdgeS002G022082E0LogY) = N3.frac (95860686834307694517241) (3569868202502990510087161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G022082E0LogY ^ 2) = (q11EdgeS002G022082E0LogY * q11EdgeS002G022082E0LogY) := pow_two q11EdgeS002G022082E0LogY
  have hBridge10 : (q11EdgeS002G022082E0LogY ^ 2) = N3.frac (95860686834307694517241) (3569868202502990510087161) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3569868202502990510087161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3569868202502990510087161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (95860686834307694517241 : Int) * (3569868202502990510087161 : Int) = (95860686834307694517241 : Int) * 1 * 3569868202502990510087161 := rfl
  have hBridge15 : (q11EdgeS002G022082E0LogP0 * (q11EdgeS002G022082E0LogY ^ 2)) = N3.frac (95860686834307694517241) (3569868202502990510087161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3569868202502990510087161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3569868202502990510087161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (95860686834307694517241 : Int) * 3569868202502990510087161 = (95860686834307694517241 : Int) * 3569868202502990510087161 := rfl
  have hBridge19 : (q11EdgeS002G022082E0LogP0 * (q11EdgeS002G022082E0LogY ^ 2)) = q11EdgeS002G022082E0LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G022082E0LogY ^ 2) 0 q11EdgeS002G022082E0LogP0 q11EdgeS002G022082E0LogP1 q11EdgeS002G022082E0LogP0_exact hBridge19
theorem q11EdgeS002G022082E0LogP2_exact : (q11EdgeS002G022082E0LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G022082E0LogP2 := by
  have hBridge1 : q11EdgeS002G022082E0LogP2 = N3.frac (9189271280345212559071651305325928172046252081) (12743958983241932459988832057946786411691817039921) := rfl
  have hBridge2 : q11EdgeS002G022082E0LogP1 = N3.frac (95860686834307694517241) (3569868202502990510087161) := rfl
  have hBridge3 : q11EdgeS002G022082E0LogY = N3.frac (-309613770421) (1889409485131) := rfl
  have hInt4 : (1889409485131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1889409485131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3569868202502990510087161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-309613770421 : Int) * (-309613770421 : Int) * (3569868202502990510087161 : Int) = (95860686834307694517241 : Int) * 1889409485131 * 1889409485131 := rfl
  have hBridge8 : (q11EdgeS002G022082E0LogY * q11EdgeS002G022082E0LogY) = N3.frac (95860686834307694517241) (3569868202502990510087161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G022082E0LogY ^ 2) = (q11EdgeS002G022082E0LogY * q11EdgeS002G022082E0LogY) := pow_two q11EdgeS002G022082E0LogY
  have hBridge10 : (q11EdgeS002G022082E0LogY ^ 2) = N3.frac (95860686834307694517241) (3569868202502990510087161) := hBridge9.trans hBridge8
  have hInt11 : (3569868202502990510087161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3569868202502990510087161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (12743958983241932459988832057946786411691817039921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (95860686834307694517241 : Int) * (95860686834307694517241 : Int) * (12743958983241932459988832057946786411691817039921 : Int) = (9189271280345212559071651305325928172046252081 : Int) * 3569868202502990510087161 * 3569868202502990510087161 := rfl
  have hBridge15 : (q11EdgeS002G022082E0LogP1 * (q11EdgeS002G022082E0LogY ^ 2)) = N3.frac (9189271280345212559071651305325928172046252081) (12743958983241932459988832057946786411691817039921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (12743958983241932459988832057946786411691817039921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (12743958983241932459988832057946786411691817039921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (9189271280345212559071651305325928172046252081 : Int) * 12743958983241932459988832057946786411691817039921 = (9189271280345212559071651305325928172046252081 : Int) * 12743958983241932459988832057946786411691817039921 := rfl
  have hBridge19 : (q11EdgeS002G022082E0LogP1 * (q11EdgeS002G022082E0LogY ^ 2)) = q11EdgeS002G022082E0LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G022082E0LogY ^ 2) 1 q11EdgeS002G022082E0LogP1 q11EdgeS002G022082E0LogP2 q11EdgeS002G022082E0LogP1_exact hBridge19
theorem q11EdgeS002G022082E0LogP3_exact : (q11EdgeS002G022082E0LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G022082E0LogP3 := by
  have hBridge1 : q11EdgeS002G022082E0LogP3 = N3.frac (880889856440670128926733697697285198744424792661219814679186686628521) (45494253948277715991456486109156141525460388915496379358208024614726554281) := rfl
  have hBridge2 : q11EdgeS002G022082E0LogP2 = N3.frac (9189271280345212559071651305325928172046252081) (12743958983241932459988832057946786411691817039921) := rfl
  have hBridge3 : q11EdgeS002G022082E0LogY = N3.frac (-309613770421) (1889409485131) := rfl
  have hInt4 : (1889409485131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1889409485131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3569868202502990510087161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-309613770421 : Int) * (-309613770421 : Int) * (3569868202502990510087161 : Int) = (95860686834307694517241 : Int) * 1889409485131 * 1889409485131 := rfl
  have hBridge8 : (q11EdgeS002G022082E0LogY * q11EdgeS002G022082E0LogY) = N3.frac (95860686834307694517241) (3569868202502990510087161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G022082E0LogY ^ 2) = (q11EdgeS002G022082E0LogY * q11EdgeS002G022082E0LogY) := pow_two q11EdgeS002G022082E0LogY
  have hBridge10 : (q11EdgeS002G022082E0LogY ^ 2) = N3.frac (95860686834307694517241) (3569868202502990510087161) := hBridge9.trans hBridge8
  have hInt11 : (12743958983241932459988832057946786411691817039921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3569868202502990510087161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (45494253948277715991456486109156141525460388915496379358208024614726554281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9189271280345212559071651305325928172046252081 : Int) * (95860686834307694517241 : Int) * (45494253948277715991456486109156141525460388915496379358208024614726554281 : Int) = (880889856440670128926733697697285198744424792661219814679186686628521 : Int) * 12743958983241932459988832057946786411691817039921 * 3569868202502990510087161 := rfl
  have hBridge15 : (q11EdgeS002G022082E0LogP2 * (q11EdgeS002G022082E0LogY ^ 2)) = N3.frac (880889856440670128926733697697285198744424792661219814679186686628521) (45494253948277715991456486109156141525460388915496379358208024614726554281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (45494253948277715991456486109156141525460388915496379358208024614726554281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (45494253948277715991456486109156141525460388915496379358208024614726554281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (880889856440670128926733697697285198744424792661219814679186686628521 : Int) * 45494253948277715991456486109156141525460388915496379358208024614726554281 = (880889856440670128926733697697285198744424792661219814679186686628521 : Int) * 45494253948277715991456486109156141525460388915496379358208024614726554281 := rfl
  have hBridge19 : (q11EdgeS002G022082E0LogP2 * (q11EdgeS002G022082E0LogY ^ 2)) = q11EdgeS002G022082E0LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G022082E0LogY ^ 2) 2 q11EdgeS002G022082E0LogP2 q11EdgeS002G022082E0LogP3 q11EdgeS002G022082E0LogP2_exact hBridge19
theorem q11EdgeS002G022082E0LogP4_exact : (q11EdgeS002G022082E0LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G022082E0LogP4 := by
  have hBridge1 : q11EdgeS002G022082E0LogP4 = N3.frac (84442706663777342109264029315352923923394688055346534637315156695258642706425191118996830561) (162408490566552748982566460084294898279136517881267447173900518488147733961063505443787054507686241) := rfl
  have hBridge2 : q11EdgeS002G022082E0LogP3 = N3.frac (880889856440670128926733697697285198744424792661219814679186686628521) (45494253948277715991456486109156141525460388915496379358208024614726554281) := rfl
  have hBridge3 : q11EdgeS002G022082E0LogY = N3.frac (-309613770421) (1889409485131) := rfl
  have hInt4 : (1889409485131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1889409485131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3569868202502990510087161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-309613770421 : Int) * (-309613770421 : Int) * (3569868202502990510087161 : Int) = (95860686834307694517241 : Int) * 1889409485131 * 1889409485131 := rfl
  have hBridge8 : (q11EdgeS002G022082E0LogY * q11EdgeS002G022082E0LogY) = N3.frac (95860686834307694517241) (3569868202502990510087161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G022082E0LogY ^ 2) = (q11EdgeS002G022082E0LogY * q11EdgeS002G022082E0LogY) := pow_two q11EdgeS002G022082E0LogY
  have hBridge10 : (q11EdgeS002G022082E0LogY ^ 2) = N3.frac (95860686834307694517241) (3569868202502990510087161) := hBridge9.trans hBridge8
  have hInt11 : (45494253948277715991456486109156141525460388915496379358208024614726554281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3569868202502990510087161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (162408490566552748982566460084294898279136517881267447173900518488147733961063505443787054507686241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (880889856440670128926733697697285198744424792661219814679186686628521 : Int) * (95860686834307694517241 : Int) * (162408490566552748982566460084294898279136517881267447173900518488147733961063505443787054507686241 : Int) = (84442706663777342109264029315352923923394688055346534637315156695258642706425191118996830561 : Int) * 45494253948277715991456486109156141525460388915496379358208024614726554281 * 3569868202502990510087161 := rfl
  have hBridge15 : (q11EdgeS002G022082E0LogP3 * (q11EdgeS002G022082E0LogY ^ 2)) = N3.frac (84442706663777342109264029315352923923394688055346534637315156695258642706425191118996830561) (162408490566552748982566460084294898279136517881267447173900518488147733961063505443787054507686241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (162408490566552748982566460084294898279136517881267447173900518488147733961063505443787054507686241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (162408490566552748982566460084294898279136517881267447173900518488147733961063505443787054507686241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (84442706663777342109264029315352923923394688055346534637315156695258642706425191118996830561 : Int) * 162408490566552748982566460084294898279136517881267447173900518488147733961063505443787054507686241 = (84442706663777342109264029315352923923394688055346534637315156695258642706425191118996830561 : Int) * 162408490566552748982566460084294898279136517881267447173900518488147733961063505443787054507686241 := rfl
  have hBridge19 : (q11EdgeS002G022082E0LogP3 * (q11EdgeS002G022082E0LogY ^ 2)) = q11EdgeS002G022082E0LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G022082E0LogY ^ 2) 3 q11EdgeS002G022082E0LogP3 q11EdgeS002G022082E0LogP4 q11EdgeS002G022082E0LogP3_exact hBridge19
theorem q11EdgeS002G022082E0LogP5_exact : (q11EdgeS002G022082E0LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G022082E0LogP5 := by
  have hBridge1 : q11EdgeS002G022082E0LogP5 = N3.frac (8094735858937667281302474467401866164580758787528841344421895647590018093276243322527939607516822424237675970202201) (579776906290043552861108100805540985978277584304569298241452875997599141792698314938794401731568359415013506738517350451801) := rfl
  have hBridge2 : q11EdgeS002G022082E0LogP4 = N3.frac (84442706663777342109264029315352923923394688055346534637315156695258642706425191118996830561) (162408490566552748982566460084294898279136517881267447173900518488147733961063505443787054507686241) := rfl
  have hBridge3 : q11EdgeS002G022082E0LogY = N3.frac (-309613770421) (1889409485131) := rfl
  have hInt4 : (1889409485131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1889409485131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3569868202502990510087161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-309613770421 : Int) * (-309613770421 : Int) * (3569868202502990510087161 : Int) = (95860686834307694517241 : Int) * 1889409485131 * 1889409485131 := rfl
  have hBridge8 : (q11EdgeS002G022082E0LogY * q11EdgeS002G022082E0LogY) = N3.frac (95860686834307694517241) (3569868202502990510087161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G022082E0LogY ^ 2) = (q11EdgeS002G022082E0LogY * q11EdgeS002G022082E0LogY) := pow_two q11EdgeS002G022082E0LogY
  have hBridge10 : (q11EdgeS002G022082E0LogY ^ 2) = N3.frac (95860686834307694517241) (3569868202502990510087161) := hBridge9.trans hBridge8
  have hInt11 : (162408490566552748982566460084294898279136517881267447173900518488147733961063505443787054507686241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3569868202502990510087161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (579776906290043552861108100805540985978277584304569298241452875997599141792698314938794401731568359415013506738517350451801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (84442706663777342109264029315352923923394688055346534637315156695258642706425191118996830561 : Int) * (95860686834307694517241 : Int) * (579776906290043552861108100805540985978277584304569298241452875997599141792698314938794401731568359415013506738517350451801 : Int) = (8094735858937667281302474467401866164580758787528841344421895647590018093276243322527939607516822424237675970202201 : Int) * 162408490566552748982566460084294898279136517881267447173900518488147733961063505443787054507686241 * 3569868202502990510087161 := rfl
  have hBridge15 : (q11EdgeS002G022082E0LogP4 * (q11EdgeS002G022082E0LogY ^ 2)) = N3.frac (8094735858937667281302474467401866164580758787528841344421895647590018093276243322527939607516822424237675970202201) (579776906290043552861108100805540985978277584304569298241452875997599141792698314938794401731568359415013506738517350451801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (579776906290043552861108100805540985978277584304569298241452875997599141792698314938794401731568359415013506738517350451801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (579776906290043552861108100805540985978277584304569298241452875997599141792698314938794401731568359415013506738517350451801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8094735858937667281302474467401866164580758787528841344421895647590018093276243322527939607516822424237675970202201 : Int) * 579776906290043552861108100805540985978277584304569298241452875997599141792698314938794401731568359415013506738517350451801 = (8094735858937667281302474467401866164580758787528841344421895647590018093276243322527939607516822424237675970202201 : Int) * 579776906290043552861108100805540985978277584304569298241452875997599141792698314938794401731568359415013506738517350451801 := rfl
  have hBridge19 : (q11EdgeS002G022082E0LogP4 * (q11EdgeS002G022082E0LogY ^ 2)) = q11EdgeS002G022082E0LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G022082E0LogY ^ 2) 4 q11EdgeS002G022082E0LogP4 q11EdgeS002G022082E0LogP5 q11EdgeS002G022082E0LogP4_exact hBridge19
theorem q11EdgeS002G022082E0LogP6_exact : (q11EdgeS002G022082E0LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G022082E0LogP6 := by
  have hBridge1 : q11EdgeS002G022082E0LogP6 = N3.frac (775966939180064429021733925558122279857002766834448973688785026775090327853463051875135564928614271033905839054132440723616786537850647441) (2069727142310382550385561081055278560151818525475684670027393099483659254471265415509682089462137818605450750157691993189441994540238026191239426961) := rfl
  have hBridge2 : q11EdgeS002G022082E0LogP5 = N3.frac (8094735858937667281302474467401866164580758787528841344421895647590018093276243322527939607516822424237675970202201) (579776906290043552861108100805540985978277584304569298241452875997599141792698314938794401731568359415013506738517350451801) := rfl
  have hBridge3 : q11EdgeS002G022082E0LogY = N3.frac (-309613770421) (1889409485131) := rfl
  have hInt4 : (1889409485131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1889409485131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3569868202502990510087161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-309613770421 : Int) * (-309613770421 : Int) * (3569868202502990510087161 : Int) = (95860686834307694517241 : Int) * 1889409485131 * 1889409485131 := rfl
  have hBridge8 : (q11EdgeS002G022082E0LogY * q11EdgeS002G022082E0LogY) = N3.frac (95860686834307694517241) (3569868202502990510087161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G022082E0LogY ^ 2) = (q11EdgeS002G022082E0LogY * q11EdgeS002G022082E0LogY) := pow_two q11EdgeS002G022082E0LogY
  have hBridge10 : (q11EdgeS002G022082E0LogY ^ 2) = N3.frac (95860686834307694517241) (3569868202502990510087161) := hBridge9.trans hBridge8
  have hInt11 : (579776906290043552861108100805540985978277584304569298241452875997599141792698314938794401731568359415013506738517350451801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3569868202502990510087161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2069727142310382550385561081055278560151818525475684670027393099483659254471265415509682089462137818605450750157691993189441994540238026191239426961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8094735858937667281302474467401866164580758787528841344421895647590018093276243322527939607516822424237675970202201 : Int) * (95860686834307694517241 : Int) * (2069727142310382550385561081055278560151818525475684670027393099483659254471265415509682089462137818605450750157691993189441994540238026191239426961 : Int) = (775966939180064429021733925558122279857002766834448973688785026775090327853463051875135564928614271033905839054132440723616786537850647441 : Int) * 579776906290043552861108100805540985978277584304569298241452875997599141792698314938794401731568359415013506738517350451801 * 3569868202502990510087161 := rfl
  have hBridge15 : (q11EdgeS002G022082E0LogP5 * (q11EdgeS002G022082E0LogY ^ 2)) = N3.frac (775966939180064429021733925558122279857002766834448973688785026775090327853463051875135564928614271033905839054132440723616786537850647441) (2069727142310382550385561081055278560151818525475684670027393099483659254471265415509682089462137818605450750157691993189441994540238026191239426961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2069727142310382550385561081055278560151818525475684670027393099483659254471265415509682089462137818605450750157691993189441994540238026191239426961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2069727142310382550385561081055278560151818525475684670027393099483659254471265415509682089462137818605450750157691993189441994540238026191239426961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (775966939180064429021733925558122279857002766834448973688785026775090327853463051875135564928614271033905839054132440723616786537850647441 : Int) * 2069727142310382550385561081055278560151818525475684670027393099483659254471265415509682089462137818605450750157691993189441994540238026191239426961 = (775966939180064429021733925558122279857002766834448973688785026775090327853463051875135564928614271033905839054132440723616786537850647441 : Int) * 2069727142310382550385561081055278560151818525475684670027393099483659254471265415509682089462137818605450750157691993189441994540238026191239426961 := rfl
  have hBridge19 : (q11EdgeS002G022082E0LogP5 * (q11EdgeS002G022082E0LogY ^ 2)) = q11EdgeS002G022082E0LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G022082E0LogY ^ 2) 5 q11EdgeS002G022082E0LogP5 q11EdgeS002G022082E0LogP6 q11EdgeS002G022082E0LogP5_exact hBridge19
def q11EdgeS002G022082E0LogPositive : QI := ⟨((480685537617 : Rat) / 274877906944), ((480685537687 : Rat) / 274877906944)⟩
theorem q11EdgeS002G022082E0LogPositive_exact : logPos q11EdgeS002G022082E0LogArgument q11EdgeS002G022082E0LogK = q11EdgeS002G022082E0LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G022082E0LogArgument q11EdgeS002G022082E0LogK q11EdgeS002G022082E0LogDown q11EdgeS002G022082E0LogUp q11EdgeS002G022082E0LogY q11EdgeS002G022082E0LogH0 q11EdgeS002G022082E0LogP6 q11EdgeS002G022082E0LogPositive
    q11EdgeS002G022082E0LogDown_exact q11EdgeS002G022082E0LogUp_exact q11EdgeS002G022082E0LogY_exact q11EdgeS002G022082E0LogH0_exact q11EdgeS002G022082E0LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G022082E0LogDown = N3.frac (789897857355) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G022082E0LogUp = N3.frac (197474464339) (274877906944) := rfl
  have hBridge6 : q11EdgeS002G022082E0LogY = N3.frac (-309613770421) (1889409485131) := rfl
  have hBridge7 : q11EdgeS002G022082E0LogH0 = N3.frac (289600584502728641882268930506377898831629698525340140433494875460181127268323937102085976936733751207577170145140594069144084) (286989568613571558666248509898742788059247404230761802629519173618811575187385665894703228857126337910431685835566088473641495) := rfl
  have hBridge8 : q11EdgeS002G022082E0LogP6 = N3.frac (775966939180064429021733925558122279857002766834448973688785026775090327853463051875135564928614271033905839054132440723616786537850647441) (2069727142310382550385561081055278560151818525475684670027393099483659254471265415509682089462137818605450750157691993189441994540238026191239426961) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (789897857355 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 789897857354 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G022082E0LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1889409485131 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1889409485130 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-309613770421 : Int) * 1 < (0 : Int) * 1889409485131 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 309613770420 rfl
  have hBridge16 : q11EdgeS002G022082E0LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G022082E0LogY) = N3.frac (309613770421) (1889409485131) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-309613770421) (1889409485131))
  have hInt18 : (1889409485131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (286989568613571558666248509898742788059247404230761802629519173618811575187385665894703228857126337910431685835566088473641495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (542240813072136036158621758155079568131222092750991888618141263769211376330901445844040814094986335671568257928525268750906570732627110845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-309613770421 : Int) * (289600584502728641882268930506377898831629698525340140433494875460181127268323937102085976936733751207577170145140594069144084 : Int) * (542240813072136036158621758155079568131222092750991888618141263769211376330901445844040814094986335671568257928525268750906570732627110845 : Int) = (-89664328884015236175797937960382890045124561612510104491111981789408506265131830327384091703493384487984929472958415140891530623546339364 : Int) * 1889409485131 * 286989568613571558666248509898742788059247404230761802629519173618811575187385665894703228857126337910431685835566088473641495 := rfl
  have hBridge22 : (q11EdgeS002G022082E0LogY * q11EdgeS002G022082E0LogH0) = N3.frac (-89664328884015236175797937960382890045124561612510104491111981789408506265131830327384091703493384487984929472958415140891530623546339364) (542240813072136036158621758155079568131222092750991888618141263769211376330901445844040814094986335671568257928525268750906570732627110845) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (542240813072136036158621758155079568131222092750991888618141263769211376330901445844040814094986335671568257928525268750906570732627110845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (542240813072136036158621758155079568131222092750991888618141263769211376330901445844040814094986335671568257928525268750906570732627110845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-89664328884015236175797937960382890045124561612510104491111981789408506265131830327384091703493384487984929472958415140891530623546339364 : Int) * (542240813072136036158621758155079568131222092750991888618141263769211376330901445844040814094986335671568257928525268750906570732627110845 : Int) = (-179328657768030472351595875920765780090249123225020208982223963578817012530263660654768183406986768975969858945916830281783061247092678728 : Int) * 1 * 542240813072136036158621758155079568131222092750991888618141263769211376330901445844040814094986335671568257928525268750906570732627110845 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G022082E0LogY * q11EdgeS002G022082E0LogH0)) = N3.frac (-179328657768030472351595875920765780090249123225020208982223963578817012530263660654768183406986768975969858945916830281783061247092678728) (542240813072136036158621758155079568131222092750991888618141263769211376330901445844040814094986335671568257928525268750906570732627110845) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1889409485131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2069727142310382550385561081055278560151818525475684670027393099483659254471265415509682089462137818605450750157691993189441994540238026191239426961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3910562094314315860319629627693205622486230453412360979256166423761562893938396898352195218596150096569888174285622545911344757449460842128177378637130490016891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (309613770421 : Int) * (775966939180064429021733925558122279857002766834448973688785026775090327853463051875135564928614271033905839054132440723616786537850647441 : Int) * (3910562094314315860319629627693205622486230453412360979256166423761562893938396898352195218596150096569888174285622545911344757449460842128177378637130490016891 : Int) = (240250049761582538107123577247099575847491167359842877453718556782365154769559731073074236358060118165555992759837537293530278859911853783583985142661 : Int) * 1889409485131 * 2069727142310382550385561081055278560151818525475684670027393099483659254471265415509682089462137818605450750157691993189441994540238026191239426961 := rfl
  have hBridge32 : ((-q11EdgeS002G022082E0LogY) * q11EdgeS002G022082E0LogP6) = N3.frac (240250049761582538107123577247099575847491167359842877453718556782365154769559731073074236358060118165555992759837537293530278859911853783583985142661) (3910562094314315860319629627693205622486230453412360979256166423761562893938396898352195218596150096569888174285622545911344757449460842128177378637130490016891) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1889409485131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1889409485131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3569868202502990510087161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-309613770421 : Int) * (-309613770421 : Int) * (3569868202502990510087161 : Int) = (95860686834307694517241 : Int) * 1889409485131 * 1889409485131 := rfl
  have hBridge37 : (q11EdgeS002G022082E0LogY * q11EdgeS002G022082E0LogY) = N3.frac (95860686834307694517241) (3569868202502990510087161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G022082E0LogY ^ 2) = (q11EdgeS002G022082E0LogY * q11EdgeS002G022082E0LogY) := pow_two q11EdgeS002G022082E0LogY
  have hBridge39 : (q11EdgeS002G022082E0LogY ^ 2) = N3.frac (95860686834307694517241) (3569868202502990510087161) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3569868202502990510087161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3569868202502990510087161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3569868202502990510087161 - (95860686834307694517241 : Int) * 1) * (3569868202502990510087161 : Int) = (3474007515668682815569920 : Int) * 1 * 3569868202502990510087161 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G022082E0LogY ^ 2)) = N3.frac (3474007515668682815569920) (3569868202502990510087161) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (3910562094314315860319629627693205622486230453412360979256166423761562893938396898352195218596150096569888174285622545911344757449460842128177378637130490016891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3569868202502990510087161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (3805552848312925131958307730870342845660059759445829637583305375535006069662928468866431927324790037383239557518321024465205286573007069604594710691091861995520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3474007515668682815569920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (240250049761582538107123577247099575847491167359842877453718556782365154769559731073074236358060118165555992759837537293530278859911853783583985142661 : Int) * 3569868202502990510087161 * (3805552848312925131958307730870342845660059759445829637583305375535006069662928468866431927324790037383239557518321024465205286573007069604594710691091861995520 : Int) = (240250049761582538107123577247099575847491167359842877453718556782365154769559731073074236358060118165555992759837537293530278859911853783583985142661 : Int) * 3910562094314315860319629627693205622486230453412360979256166423761562893938396898352195218596150096569888174285622545911344757449460842128177378637130490016891 * (3474007515668682815569920 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G022082E0LogY) * q11EdgeS002G022082E0LogP6) / ((1 : Rat) - (q11EdgeS002G022082E0LogY ^ 2))) = N3.frac (240250049761582538107123577247099575847491167359842877453718556782365154769559731073074236358060118165555992759837537293530278859911853783583985142661) (3805552848312925131958307730870342845660059759445829637583305375535006069662928468866431927324790037383239557518321024465205286573007069604594710691091861995520) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (3805552848312925131958307730870342845660059759445829637583305375535006069662928468866431927324790037383239557518321024465205286573007069604594710691091861995520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1902776424156462565979153865435171422830029879722914818791652687767503034831464234433215963662395018691619778759160512232602643286503534802297355345545930997760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (240250049761582538107123577247099575847491167359842877453718556782365154769559731073074236358060118165555992759837537293530278859911853783583985142661 : Int) * (1902776424156462565979153865435171422830029879722914818791652687767503034831464234433215963662395018691619778759160512232602643286503534802297355345545930997760 : Int) = (240250049761582538107123577247099575847491167359842877453718556782365154769559731073074236358060118165555992759837537293530278859911853783583985142661 : Int) * 1 * 3805552848312925131958307730870342845660059759445829637583305375535006069662928468866431927324790037383239557518321024465205286573007069604594710691091861995520 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G022082E0LogY) * q11EdgeS002G022082E0LogP6) / ((1 : Rat) - (q11EdgeS002G022082E0LogY ^ 2)))) = N3.frac (240250049761582538107123577247099575847491167359842877453718556782365154769559731073074236358060118165555992759837537293530278859911853783583985142661) (1902776424156462565979153865435171422830029879722914818791652687767503034831464234433215963662395018691619778759160512232602643286503534802297355345545930997760) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge61 : (q11EdgeS002G022082E0LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS002G022082E0LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS002G022082E0LogK : Rat) = N3.frac (3) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (3 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G022082E0LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((197474464339 : Int) * 1099511627776 - (789897857355 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS002G022082E0LogUp - q11EdgeS002G022082E0LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (789897857355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (789897857355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (789897857355 : Int) = (1 : Int) * 1099511627776 * (789897857355 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G022082E0LogUp - q11EdgeS002G022082E0LogDown) / q11EdgeS002G022082E0LogDown) = N3.frac (1) (789897857355) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (542240813072136036158621758155079568131222092750991888618141263769211376330901445844040814094986335671568257928525268750906570732627110845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1902776424156462565979153865435171422830029879722914818791652687767503034831464234433215963662395018691619778759160512232602643286503534802297355345545930997760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (4186108133144217645154138503957377130226065735390412601341635913088506676629221315753075120057269041121563513270153126911725815230307776565054181760201048195072 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-179328657768030472351595875920765780090249123225020208982223963578817012530263660654768183406986768975969858945916830281783061247092678728 : Int) * 1902776424156462565979153865435171422830029879722914818791652687767503034831464234433215963662395018691619778759160512232602643286503534802297355345545930997760 - (240250049761582538107123577247099575847491167359842877453718556782365154769559731073074236358060118165555992759837537293530278859911853783583985142661 : Int) * 542240813072136036158621758155079568131222092750991888618141263769211376330901445844040814094986335671568257928525268750906570732627110845) * (4186108133144217645154138503957377130226065735390412601341635913088506676629221315753075120057269041121563513270153126911725815230307776565054181760201048195072 : Int) = (-1384420233552805619446914955135113184263780695080175708612853714772451755520036757554233316847104067679896328465381270680058722515237943115738936465379697937547 : Int) * 542240813072136036158621758155079568131222092750991888618141263769211376330901445844040814094986335671568257928525268750906570732627110845 * 1902776424156462565979153865435171422830029879722914818791652687767503034831464234433215963662395018691619778759160512232602643286503534802297355345545930997760 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G022082E0LogY * q11EdgeS002G022082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS002G022082E0LogY) * q11EdgeS002G022082E0LogP6) / ((1 : Rat) - (q11EdgeS002G022082E0LogY ^ 2))))) = N3.frac (-1384420233552805619446914955135113184263780695080175708612853714772451755520036757554233316847104067679896328465381270680058722515237943115738936465379697937547) (4186108133144217645154138503957377130226065735390412601341635913088506676629221315753075120057269041121563513270153126911725815230307776565054181760201048195072) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G022082E0LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (4186108133144217645154138503957377130226065735390412601341635913088506676629221315753075120057269041121563513270153126911725815230307776565054181760201048195072 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (1996091906139477560593671085337341847527535312361913967772310215515378320994005830647027549770960350571424252162052691894400508513597381861235705261326336000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-1384420233552805619446914955135113184263780695080175708612853714772451755520036757554233316847104067679896328465381270680058722515237943115738936465379697937547 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 4186108133144217645154138503957377130226065735390412601341635913088506676629221315753075120057269041121563513270153126911725815230307776565054181760201048195072) * (1996091906139477560593671085337341847527535312361913967772310215515378320994005830647027549770960350571424252162052691894400508513597381861235705261326336000000000000000000000 : Int) = (3490613420711091138976553869298928640148044125725687988491870130787006996377955817094338677997518000027364177107526167882774489042138032065619000736272037570993586051002483961 : Int) * 4186108133144217645154138503957377130226065735390412601341635913088506676629221315753075120057269041121563513270153126911725815230307776565054181760201048195072 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G022082E0LogY * q11EdgeS002G022082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS002G022082E0LogY) * q11EdgeS002G022082E0LogP6) / ((1 : Rat) - (q11EdgeS002G022082E0LogY ^ 2))))) + ((q11EdgeS002G022082E0LogK : Rat) * L2.lo)) = N3.frac (3490613420711091138976553869298928640148044125725687988491870130787006996377955817094338677997518000027364177107526167882774489042138032065619000736272037570993586051002483961) (1996091906139477560593671085337341847527535312361913967772310215515378320994005830647027549770960350571424252162052691894400508513597381861235705261326336000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (542240813072136036158621758155079568131222092750991888618141263769211376330901445844040814094986335671568257928525268750906570732627110845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1902776424156462565979153865435171422830029879722914818791652687767503034831464234433215963662395018691619778759160512232602643286503534802297355345545930997760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (6976846888573696075256897506595628550376776225650687668902726521814177794382035526255125200095448401869272522116921878186209692050512960941756969600335080325120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-179328657768030472351595875920765780090249123225020208982223963578817012530263660654768183406986768975969858945916830281783061247092678728 : Int) * 1902776424156462565979153865435171422830029879722914818791652687767503034831464234433215963662395018691619778759160512232602643286503534802297355345545930997760 + (240250049761582538107123577247099575847491167359842877453718556782365154769559731073074236358060118165555992759837537293530278859911853783583985142661 : Int) * 542240813072136036158621758155079568131222092750991888618141263769211376330901445844040814094986335671568257928525268750906570732627110845) * (6976846888573696075256897506595628550376776225650687668902726521814177794382035526255125200095448401869272522116921878186209692050512960941756969600335080325120 : Int) = (-2307367054159509000826586312439615740627570935585357620382575089960150176129383460946950833542629046174053014228224837561289264039507860220211299696016938849731 : Int) * 542240813072136036158621758155079568131222092750991888618141263769211376330901445844040814094986335671568257928525268750906570732627110845 * 1902776424156462565979153865435171422830029879722914818791652687767503034831464234433215963662395018691619778759160512232602643286503534802297355345545930997760 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G022082E0LogY * q11EdgeS002G022082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS002G022082E0LogY) * q11EdgeS002G022082E0LogP6) / ((1 : Rat) - (q11EdgeS002G022082E0LogY ^ 2))))) = N3.frac (-2307367054159509000826586312439615740627570935585357620382575089960150176129383460946950833542629046174053014228224837561289264039507860220211299696016938849731) (6976846888573696075256897506595628550376776225650687668902726521814177794382035526255125200095448401869272522116921878186209692050512960941756969600335080325120) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (6976846888573696075256897506595628550376776225650687668902726521814177794382035526255125200095448401869272522116921878186209692050512960941756969600335080325120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (789897857355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (20930540665721088225770692519786885651130328676952063006708179565442533383146106578765375600286345205607817566350765634558629076151538882825270908801005240975360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-2307367054159509000826586312439615740627570935585357620382575089960150176129383460946950833542629046174053014228224837561289264039507860220211299696016938849731 : Int) * 789897857355 + (1 : Int) * 6976846888573696075256897506595628550376776225650687668902726521814177794382035526255125200095448401869272522116921878186209692050512960941756969600335080325120) * (20930540665721088225770692519786885651130328676952063006708179565442533383146106578765375600286345205607817566350765634558629076151538882825270908801005240975360 : Int) = (-6922101162452029221189646669211021683951789138373905790144666765822979195578799299570567755422135439600605325786242354932859550513747707333437236176139086201161 : Int) * 6976846888573696075256897506595628550376776225650687668902726521814177794382035526255125200095448401869272522116921878186209692050512960941756969600335080325120 * 789897857355 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G022082E0LogY * q11EdgeS002G022082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS002G022082E0LogY) * q11EdgeS002G022082E0LogP6) / ((1 : Rat) - (q11EdgeS002G022082E0LogY ^ 2))))) + ((q11EdgeS002G022082E0LogUp - q11EdgeS002G022082E0LogDown) / q11EdgeS002G022082E0LogDown)) = N3.frac (-6922101162452029221189646669211021683951789138373905790144666765822979195578799299570567755422135439600605325786242354932859550513747707333437236176139086201161) (20930540665721088225770692519786885651130328676952063006708179565442533383146106578765375600286345205607817566350765634558629076151538882825270908801005240975360) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G022082E0LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (20930540665721088225770692519786885651130328676952063006708179565442533383146106578765375600286345205607817566350765634558629076151538882825270908801005240975360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (1996091906139477560593671085337341847527535312361913967772310215515378320994005830647027549770960350571424252162052691894400508513597381861235705261326336000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-6922101162452029221189646669211021683951789138373905790144666765822979195578799299570567755422135439600605325786242354932859550513747707333437236176139086201161 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 20930540665721088225770692519786885651130328676952063006708179565442533383146106578765375600286345205607817566350765634558629076151538882825270908801005240975360) * (1996091906139477560593671085337341847527535312361913967772310215515378320994005830647027549770960350571424252162052691894400508513597381861235705261326336000000000000000000000 : Int) = (3490613421217682828668833659076847217537229689250538205345297330538873887384569455676275173679549938440523780545095121786378759477613792062885134366949644166514541396766931719 : Int) * 20930540665721088225770692519786885651130328676952063006708179565442533383146106578765375600286345205607817566350765634558629076151538882825270908801005240975360 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G022082E0LogY * q11EdgeS002G022082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS002G022082E0LogY) * q11EdgeS002G022082E0LogP6) / ((1 : Rat) - (q11EdgeS002G022082E0LogY ^ 2))))) + ((q11EdgeS002G022082E0LogUp - q11EdgeS002G022082E0LogDown) / q11EdgeS002G022082E0LogDown)) + ((q11EdgeS002G022082E0LogK : Rat) * L2.hi)) = N3.frac (3490613421217682828668833659076847217537229689250538205345297330538873887384569455676275173679549938440523780545095121786378759477613792062885134366949644166514541396766931719) (1996091906139477560593671085337341847527535312361913967772310215515378320994005830647027549770960350571424252162052691894400508513597381861235705261326336000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (1996091906139477560593671085337341847527535312361913967772310215515378320994005830647027549770960350571424252162052691894400508513597381861235705261326336000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1922742150468 : Int) * 1996091906139477560593671085337341847527535312361913967772310215515378320994005830647027549770960350571424252162052691894400508513597381861235705261326336000000000000000000000 ≤ (3490613420711091138976553869298928640148044125725687988491870130787006996377955817094338677997518000027364177107526167882774489042138032065619000736272037570993586051002483961 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 415032827294666159623973924100726964771430789249091679573022706024774420808075500629726982683759682612960991136963490740890473139114842585789321072261712593268896578442100736 rfl
  have hInt115 : (3490613420711091138976553869298928640148044125725687988491870130787006996377955817094338677997518000027364177107526167882774489042138032065619000736272037570993586051002483961 : Int) * 1099511627776 < ((1922742150468 : Int)+1) * 1996091906139477560593671085337341847527535312361913967772310215515378320994005830647027549770960350571424252162052691894400508513597381861235705261326336000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1581059078844811400969697161236614882756104523112822288199287509490603900185930330017300567087200667958463261025089201153510035374482539275446384189064623406731103421557899263 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G022082E0LogY * q11EdgeS002G022082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS002G022082E0LogY) * q11EdgeS002G022082E0LogP6) / ((1 : Rat) - (q11EdgeS002G022082E0LogY ^ 2))))) + ((q11EdgeS002G022082E0LogK : Rat) * L2.lo))) = N3.frac (1922742150468) 1099511627776 := root129_rdn_cert (1922742150468 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (1996091906139477560593671085337341847527535312361913967772310215515378320994005830647027549770960350571424252162052691894400508513597381861235705261326336000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1922742150748 : Int)-1) * 1996091906139477560593671085337341847527535312361913967772310215515378320994005830647027549770960350571424252162052691894400508513597381861235705261326336000000000000000000000 < (3490613421217682828668833659076847217537229689250538205345297330538873887384569455676275173679549938440523780545095121786378759477613792062885134366949644166514541396766931719 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 508844365733258953136081681355998714716992799373423874587141202796359802227601467721172516459519868113680336717703232058013849430237201445299590875213211533345758046735826943 rfl
  have hInt119 : (3490613421217682828668833659076847217537229689250538205345297330538873887384569455676275173679549938440523780545095121786378759477613792062885134366949644166514541396766931719 : Int) * 1099511627776 ≤ (1922742150748 : Int) * 1996091906139477560593671085337341847527535312361913967772310215515378320994005830647027549770960350571424252162052691894400508513597381861235705261326336000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1487247540406218607457589403981343132810542512988490093185169012719018518766404362925855033311440482457743915444349459836386659083360180415936114386113124466654241953264173056 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G022082E0LogY * q11EdgeS002G022082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS002G022082E0LogY) * q11EdgeS002G022082E0LogP6) / ((1 : Rat) - (q11EdgeS002G022082E0LogY ^ 2))))) + ((q11EdgeS002G022082E0LogUp - q11EdgeS002G022082E0LogDown) / q11EdgeS002G022082E0LogDown)) + ((q11EdgeS002G022082E0LogK : Rat) * L2.hi))) = N3.frac (1922742150748) 1099511627776 := root129_rup_cert (1922742150748 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G022082E0LogPositive.lo = N3.frac (480685537617) (274877906944) := rfl
  have hBridge122 : q11EdgeS002G022082E0LogPositive.hi = N3.frac (480685537687) (274877906944) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1922742150468 : Int) * 274877906944 = (480685537617 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G022082E0LogY * q11EdgeS002G022082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS002G022082E0LogY) * q11EdgeS002G022082E0LogP6) / ((1 : Rat) - (q11EdgeS002G022082E0LogY ^ 2))))) + ((q11EdgeS002G022082E0LogK : Rat) * L2.lo))) = q11EdgeS002G022082E0LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1922742150748 : Int) * 274877906944 = (480685537687 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G022082E0LogY * q11EdgeS002G022082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS002G022082E0LogY) * q11EdgeS002G022082E0LogP6) / ((1 : Rat) - (q11EdgeS002G022082E0LogY ^ 2))))) + ((q11EdgeS002G022082E0LogUp - q11EdgeS002G022082E0LogDown) / q11EdgeS002G022082E0LogDown)) + ((q11EdgeS002G022082E0LogK : Rat) * L2.hi))) = q11EdgeS002G022082E0LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G022082E0LogValue : QI := ⟨((480685537617 : Rat) / 274877906944), ((480685537687 : Rat) / 274877906944)⟩
theorem q11EdgeS002G022082E0LogValue_exact : logI q11EdgeS002G022082E0LogArgument = q11EdgeS002G022082E0LogValue := by
  refine q11LogI082_exact q11EdgeS002G022082E0LogArgument q11EdgeS002G022082E0LogK q11EdgeS002G022082E0LogPositive q11EdgeS002G022082E0LogValue q11EdgeS002G022082E0LogK_exact q11EdgeS002G022082E0LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G022082E0LogArgument = N3.frac (145470525278544903949260773424401154758533921) (25311268500262949416796221301077248025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25311268500262949416796221301077248025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25311268500262949416796221301077248024999999 rfl
  have hInt7 : (0 : Int) * 25311268500262949416796221301077248025000000 < (145470525278544903949260773424401154758533921 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 145470525278544903949260773424401154758533920 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G022082E0LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G022082E0LogPositive.lo = N3.frac (480685537617) (274877906944) := rfl
  have hBridge10 : q11EdgeS002G022082E0LogPositive.hi = N3.frac (480685537687) (274877906944) := rfl
  have hBridge11 : q11EdgeS002G022082E0LogValue.lo = N3.frac (480685537617) (274877906944) := rfl
  have hBridge12 : q11EdgeS002G022082E0LogValue.hi = N3.frac (480685537687) (274877906944) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (480685537617 : Int) * 274877906944 = (480685537617 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS002G022082E0LogPositive.lo = q11EdgeS002G022082E0LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (480685537687 : Int) * 274877906944 = (480685537687 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS002G022082E0LogPositive.hi = q11EdgeS002G022082E0LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G022082E0AtanMagnitude : Rat := ((12027339209819199267089 : Rat) / 902018187450000000000)
def q11EdgeS002G022082E0AtanReduced : Rat := ((902018187450000000000 : Rat) / 12027339209819199267089)
def q11EdgeS002G022082E0AtanRatio : Rat := ((902018187450000000000 : Rat) / 12027339209819199267089)
def q11EdgeS002G022082E0AtanDown : Rat := ((41230211781 : Rat) / 549755813888)
def q11EdgeS002G022082E0AtanUp : Rat := ((82460423563 : Rat) / 1099511627776)
def q11EdgeS002G022082E0AtanIndex : Nat := 0
theorem q11EdgeS002G022082E0AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G022082E0AtanArgument = q11EdgeS002G022082E0AtanMagnitude := by
  have hBridge1 : q11EdgeS002G022082E0AtanArgument = N3.frac (12027339209819199267089) (902018187450000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (902018187450000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 902018187449999999999 rfl
  have hInt5 : (0 : Int) * 902018187450000000000 ≤ (12027339209819199267089 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12027339209819199267089 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G022082E0AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G022082E0AtanMagnitude = N3.frac (12027339209819199267089) (902018187450000000000) := rfl
  have hInt8 : (902018187450000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (902018187450000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (12027339209819199267089 : Int) * 902018187450000000000 = (12027339209819199267089 : Int) * 902018187450000000000 := rfl
  have hBridge11 : q11EdgeS002G022082E0AtanArgument = q11EdgeS002G022082E0AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G022082E0AtanReduced_exact : q11AtanPArg082 q11EdgeS002G022082E0AtanMagnitude = q11EdgeS002G022082E0AtanReduced := by
  have hBridge1 : q11EdgeS002G022082E0AtanMagnitude = N3.frac (12027339209819199267089) (902018187450000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (902018187450000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 902018187449999999999 rfl
  have hInt5 : (1 : Int) * 902018187450000000000 < (12027339209819199267089 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11125321022369199267088 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G022082E0AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (902018187450000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (12027339209819199267089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (12027339209819199267089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 902018187450000000000 * (12027339209819199267089 : Int) = (902018187450000000000 : Int) * 1 * (12027339209819199267089 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G022082E0AtanMagnitude) = N3.frac (902018187450000000000) (12027339209819199267089) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G022082E0AtanReduced = N3.frac (902018187450000000000) (12027339209819199267089) := rfl
  have hInt14 : (12027339209819199267089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (12027339209819199267089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (902018187450000000000 : Int) * 12027339209819199267089 = (902018187450000000000 : Int) * 12027339209819199267089 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G022082E0AtanMagnitude) = q11EdgeS002G022082E0AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G022082E0AtanIndex_exact : atIdx q11EdgeS002G022082E0AtanReduced = q11EdgeS002G022082E0AtanIndex := by
  have hBridge1 : q11EdgeS002G022082E0AtanReduced = N3.frac (902018187450000000000) (12027339209819199267089) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (12027339209819199267089 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12027339209819199267088 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (902018187450000000000 : Int) * 8 < (1 : Int) * 12027339209819199267089 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4811193710219199267088 rfl
  have hBridge13 : q11EdgeS002G022082E0AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G022082E0AtanIndex]
theorem q11EdgeS002G022082E0AtanRatio_exact : (q11EdgeS002G022082E0AtanReduced - (q11EdgeS002G022082E0AtanIndex : Rat) / 4) / (1 + q11EdgeS002G022082E0AtanReduced * ((q11EdgeS002G022082E0AtanIndex : Rat) / 4)) = q11EdgeS002G022082E0AtanRatio := by
  have hBridge1 : q11EdgeS002G022082E0AtanReduced = N3.frac (902018187450000000000) (12027339209819199267089) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G022082E0AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G022082E0AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G022082E0AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G022082E0AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (12027339209819199267089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (12027339209819199267089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((902018187450000000000 : Int) * 1 - (0 : Int) * 12027339209819199267089) * (12027339209819199267089 : Int) = (902018187450000000000 : Int) * 12027339209819199267089 * 1 := rfl
  have hBridge16 : (q11EdgeS002G022082E0AtanReduced - ((q11EdgeS002G022082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (902018187450000000000) (12027339209819199267089) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (12027339209819199267089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (902018187450000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 12027339209819199267089 * 1 := rfl
  have hBridge22 : (q11EdgeS002G022082E0AtanReduced * ((q11EdgeS002G022082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G022082E0AtanReduced * ((q11EdgeS002G022082E0AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (12027339209819199267089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (12027339209819199267089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (902018187450000000000 : Int) * 1 * (12027339209819199267089 : Int) = (902018187450000000000 : Int) * 12027339209819199267089 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G022082E0AtanReduced - ((q11EdgeS002G022082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G022082E0AtanReduced * ((q11EdgeS002G022082E0AtanIndex : Rat) / (4 : Rat))))) = N3.frac (902018187450000000000) (12027339209819199267089) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G022082E0AtanRatio = N3.frac (902018187450000000000) (12027339209819199267089) := rfl
  have hInt35 : (12027339209819199267089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (12027339209819199267089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (902018187450000000000 : Int) * 12027339209819199267089 = (902018187450000000000 : Int) * 12027339209819199267089 := rfl
  have hBridge38 : ((q11EdgeS002G022082E0AtanReduced - ((q11EdgeS002G022082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G022082E0AtanReduced * ((q11EdgeS002G022082E0AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G022082E0AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G022082E0AtanDown_exact : rdn q11EdgeS002G022082E0AtanRatio = q11EdgeS002G022082E0AtanDown := by
  have hBridge1 : q11EdgeS002G022082E0AtanRatio = N3.frac (902018187450000000000) (12027339209819199267089) := rfl
  have hInt2 : 0 < (12027339209819199267089 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (82460423562 : Int) * 12027339209819199267089 ≤ (902018187450000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1165033607361093248982 rfl
  have hInt4 : (902018187450000000000 : Int) * 1099511627776 < ((82460423562 : Int)+1) * 12027339209819199267089 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10862305602458106018106 rfl
  have hBridge5 : (rdn q11EdgeS002G022082E0AtanRatio) = N3.frac (82460423562) 1099511627776 := root129_rdn_cert (82460423562 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G022082E0AtanDown = N3.frac (41230211781) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (82460423562 : Int) * 549755813888 = (41230211781 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G022082E0AtanRatio) = q11EdgeS002G022082E0AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G022082E0AtanUp_exact : rup q11EdgeS002G022082E0AtanRatio = q11EdgeS002G022082E0AtanUp := by
  have hBridge1 : q11EdgeS002G022082E0AtanRatio = N3.frac (902018187450000000000) (12027339209819199267089) := rfl
  have hInt2 : 0 < (12027339209819199267089 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((82460423563 : Int)-1) * 12027339209819199267089 < (902018187450000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1165033607361093248981 rfl
  have hInt4 : (902018187450000000000 : Int) * 1099511627776 ≤ (82460423563 : Int) * 12027339209819199267089 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10862305602458106018107 rfl
  have hBridge5 : (rup q11EdgeS002G022082E0AtanRatio) = N3.frac (82460423563) 1099511627776 := root129_rup_cert (82460423563 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G022082E0AtanUp = N3.frac (82460423563) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (82460423563 : Int) * 1099511627776 = (82460423563 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G022082E0AtanRatio) = q11EdgeS002G022082E0AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G022082E0AtanH0 : Rat := ((88095573497683207225612609688876935976756854069030046759379656260189827872957024756767215013441391951045451019110171263 : Rat) / (35 * 2 ^ 390))
def q11EdgeS002G022082E0AtanH1 : Rat := ((291047890750555430117828827012098879457938038128219404263448589228747951266034035242027715880571 : Rat) / (105 * 2 ^ 312))
def q11EdgeS002G022082E0AtanH2 : Rat := ((192475887606746749016553819849792759921898040051365219521600502162041583 : Rat) / (35 * 2 ^ 234))
def q11EdgeS002G022082E0AtanH3 : Rat := ((90946090496872060434103773664032296223378114981 : Rat) / (7 * 2 ^ 156))
def q11EdgeS002G022082E0AtanH4 : Rat := ((300840602788061384519485 : Rat) / (9 * 2 ^ 78))
def q11EdgeS002G022082E0AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G022082E0AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G022082E0AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G022082E0AtanP1 : Rat := ((1699930363506111191961 : Rat) / (1 * 2 ^ 78))
def q11EdgeS002G022082E0AtanP2 : Rat := ((2889763240770019333793399362314184191025521 : Rat) / (1 * 2 ^ 156))
def q11EdgeS002G022082E0AtanP3 : Rat := ((4912396276328776883883628261481912130873804320091351952281036681 : Rat) / (1 * 2 ^ 234))
def q11EdgeS002G022082E0AtanP4 : Rat := ((8350731587705644730363840238125572196802446417841866650313966680125565070477673321441 : Rat) / (1 * 2 ^ 312))
def q11EdgeS002G022082E0AtanP5 : Rat := ((14195662183430421701236517925763252016224197599288821480840597230115372767201619539680737029435474408135801 : Rat) / (1 * 2 ^ 390))
def q11EdgeS002G022082E0AtanP6 : Rat := ((24131637175688832856157734017520427566989664902965639999354414080097995948402169915035618834193233651058080642864884240067495761 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS002G022082E0AtanH6_exact : hsum (-q11EdgeS002G022082E0AtanDown ^ 2) 6 0 = q11EdgeS002G022082E0AtanH6 := by
  have hBridge1 : q11EdgeS002G022082E0AtanDown = N3.frac (41230211781) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (41230211781 : Int) * (41230211781 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1699930363506111191961 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G022082E0AtanDown * q11EdgeS002G022082E0AtanDown) = N3.frac (1699930363506111191961) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G022082E0AtanDown ^ 2) = (q11EdgeS002G022082E0AtanDown * q11EdgeS002G022082E0AtanDown) := pow_two q11EdgeS002G022082E0AtanDown
  have hBridge8 : (q11EdgeS002G022082E0AtanDown ^ 2) = N3.frac (1699930363506111191961) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G022082E0AtanDown ^ 2)) = N3.frac (-1699930363506111191961) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1699930363506111191961) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G022082E0AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G022082E0AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G022082E0AtanH5_exact : hsum (-q11EdgeS002G022082E0AtanDown ^ 2) 5 1 = q11EdgeS002G022082E0AtanH5 := by
  have hBridge1 : q11EdgeS002G022082E0AtanDown = N3.frac (41230211781) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (41230211781 : Int) * (41230211781 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1699930363506111191961 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G022082E0AtanDown * q11EdgeS002G022082E0AtanDown) = N3.frac (1699930363506111191961) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G022082E0AtanDown ^ 2) = (q11EdgeS002G022082E0AtanDown * q11EdgeS002G022082E0AtanDown) := pow_two q11EdgeS002G022082E0AtanDown
  have hBridge8 : (q11EdgeS002G022082E0AtanDown ^ 2) = N3.frac (1699930363506111191961) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G022082E0AtanDown ^ 2)) = N3.frac (-1699930363506111191961) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1699930363506111191961) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G022082E0AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G022082E0AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1699930363506111191961 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G022082E0AtanDown ^ 2)) * q11EdgeS002G022082E0AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G022082E0AtanDown ^ 2)) * q11EdgeS002G022082E0AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G022082E0AtanDown ^ 2)) * q11EdgeS002G022082E0AtanH6)) = q11EdgeS002G022082E0AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G022082E0AtanDown ^ 2) 5 0 q11EdgeS002G022082E0AtanH6 q11EdgeS002G022082E0AtanH5 q11EdgeS002G022082E0AtanH6_exact hBridge33
private theorem root158SharedFracBridge_c252dd83580c4e15 : q11EdgeS002G022082E0AtanH4 = N3.frac (300840602788061384519485) (((9 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS002G022082E0AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G022082E0AtanH4_exact : hsum (-q11EdgeS002G022082E0AtanDown ^ 2) 4 2 = q11EdgeS002G022082E0AtanH4 := by
  have hBridge1 : q11EdgeS002G022082E0AtanDown = N3.frac (41230211781) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (41230211781 : Int) * (41230211781 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1699930363506111191961 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G022082E0AtanDown * q11EdgeS002G022082E0AtanDown) = N3.frac (1699930363506111191961) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G022082E0AtanDown ^ 2) = (q11EdgeS002G022082E0AtanDown * q11EdgeS002G022082E0AtanDown) := pow_two q11EdgeS002G022082E0AtanDown
  have hBridge8 : (q11EdgeS002G022082E0AtanDown ^ 2) = N3.frac (1699930363506111191961) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G022082E0AtanDown ^ 2)) = N3.frac (-1699930363506111191961) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1699930363506111191961) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G022082E0AtanH4 = N3.frac (300840602788061384519485) (((9 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_c252dd83580c4e15
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G022082E0AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-1699930363506111191961 : Int) * (1 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (-154539123955101017451 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G022082E0AtanDown ^ 2)) * q11EdgeS002G022082E0AtanH5) = N3.frac (-154539123955101017451) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 78 : Nat) : Int) + (-154539123955101017451 : Int) * 9) * (((9 * 2 ^ 78 : Nat) : Int) : Int) = (300840602788061384519485 : Int) * 9 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G022082E0AtanDown ^ 2)) * q11EdgeS002G022082E0AtanH5)) = N3.frac (300840602788061384519485) (((9 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (300840602788061384519485 : Int) * ((9 * 2 ^ 78 : Nat) : Int) = (300840602788061384519485 : Int) * ((9 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G022082E0AtanDown ^ 2)) * q11EdgeS002G022082E0AtanH5)) = q11EdgeS002G022082E0AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G022082E0AtanDown ^ 2) 4 1 q11EdgeS002G022082E0AtanH5 q11EdgeS002G022082E0AtanH4 q11EdgeS002G022082E0AtanH5_exact hBridge33
private theorem root158SharedFracBridge_cba6316ea8ea6f10 : q11EdgeS002G022082E0AtanH3 = N3.frac (90946090496872060434103773664032296223378114981) (((7 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS002G022082E0AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G022082E0AtanH3_exact : hsum (-q11EdgeS002G022082E0AtanDown ^ 2) 3 3 = q11EdgeS002G022082E0AtanH3 := by
  have hBridge1 : q11EdgeS002G022082E0AtanDown = N3.frac (41230211781) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (41230211781 : Int) * (41230211781 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1699930363506111191961 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G022082E0AtanDown * q11EdgeS002G022082E0AtanDown) = N3.frac (1699930363506111191961) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G022082E0AtanDown ^ 2) = (q11EdgeS002G022082E0AtanDown * q11EdgeS002G022082E0AtanDown) := pow_two q11EdgeS002G022082E0AtanDown
  have hBridge8 : (q11EdgeS002G022082E0AtanDown ^ 2) = N3.frac (1699930363506111191961) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G022082E0AtanDown ^ 2)) = N3.frac (-1699930363506111191961) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1699930363506111191961) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G022082E0AtanH3 = N3.frac (90946090496872060434103773664032296223378114981) (((7 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_cba6316ea8ea6f10
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G022082E0AtanH4 = N3.frac (300840602788061384519485) (((9 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_c252dd83580c4e15
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt22 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-1699930363506111191961 : Int) * (300840602788061384519485 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (-56823119472767421946646911533627500731095565 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((9 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G022082E0AtanDown ^ 2)) * q11EdgeS002G022082E0AtanH4) = N3.frac (-56823119472767421946646911533627500731095565) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((7 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 156 : Nat) : Int) + (-56823119472767421946646911533627500731095565 : Int) * 7) * (((7 * 2 ^ 156 : Nat) : Int) : Int) = (90946090496872060434103773664032296223378114981 : Int) * 7 * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G022082E0AtanDown ^ 2)) * q11EdgeS002G022082E0AtanH4)) = N3.frac (90946090496872060434103773664032296223378114981) (((7 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((7 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt31 : (((7 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt32 : (90946090496872060434103773664032296223378114981 : Int) * ((7 * 2 ^ 156 : Nat) : Int) = (90946090496872060434103773664032296223378114981 : Int) * ((7 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G022082E0AtanDown ^ 2)) * q11EdgeS002G022082E0AtanH4)) = q11EdgeS002G022082E0AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G022082E0AtanDown ^ 2) 3 2 q11EdgeS002G022082E0AtanH4 q11EdgeS002G022082E0AtanH3 q11EdgeS002G022082E0AtanH4_exact hBridge33
private theorem root158SharedFracBridge_aae03ecc5e8ca5e8 : q11EdgeS002G022082E0AtanH2 = N3.frac (192475887606746749016553819849792759921898040051365219521600502162041583) (((35 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS002G022082E0AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G022082E0AtanH2_exact : hsum (-q11EdgeS002G022082E0AtanDown ^ 2) 2 4 = q11EdgeS002G022082E0AtanH2 := by
  have hBridge1 : q11EdgeS002G022082E0AtanDown = N3.frac (41230211781) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (41230211781 : Int) * (41230211781 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1699930363506111191961 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G022082E0AtanDown * q11EdgeS002G022082E0AtanDown) = N3.frac (1699930363506111191961) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G022082E0AtanDown ^ 2) = (q11EdgeS002G022082E0AtanDown * q11EdgeS002G022082E0AtanDown) := pow_two q11EdgeS002G022082E0AtanDown
  have hBridge8 : (q11EdgeS002G022082E0AtanDown ^ 2) = N3.frac (1699930363506111191961) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G022082E0AtanDown ^ 2)) = N3.frac (-1699930363506111191961) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1699930363506111191961) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G022082E0AtanH2 = N3.frac (192475887606746749016553819849792759921898040051365219521600502162041583) (((35 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_aae03ecc5e8ca5e8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G022082E0AtanH3 = N3.frac (90946090496872060434103773664032296223378114981) (((7 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_cba6316ea8ea6f10
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((7 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt22 : (((7 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt23 : (-1699930363506111191961 : Int) * (90946090496872060434103773664032296223378114981 : Int) * (((7 * 2 ^ 234 : Nat) : Int) : Int) = (-154602020677807406323868858792790549346602233881120804590035220867741 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((7 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G022082E0AtanDown ^ 2)) * q11EdgeS002G022082E0AtanH3) = N3.frac (-154602020677807406323868858792790549346602233881120804590035220867741) (((7 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((7 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt27 : (((35 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt28 : ((1 : Int) * ((7 * 2 ^ 234 : Nat) : Int) + (-154602020677807406323868858792790549346602233881120804590035220867741 : Int) * 5) * (((35 * 2 ^ 234 : Nat) : Int) : Int) = (192475887606746749016553819849792759921898040051365219521600502162041583 : Int) * 5 * ((7 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G022082E0AtanDown ^ 2)) * q11EdgeS002G022082E0AtanH3)) = N3.frac (192475887606746749016553819849792759921898040051365219521600502162041583) (((35 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((35 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt31 : (((35 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt32 : (192475887606746749016553819849792759921898040051365219521600502162041583 : Int) * ((35 * 2 ^ 234 : Nat) : Int) = (192475887606746749016553819849792759921898040051365219521600502162041583 : Int) * ((35 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G022082E0AtanDown ^ 2)) * q11EdgeS002G022082E0AtanH3)) = q11EdgeS002G022082E0AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G022082E0AtanDown ^ 2) 2 3 q11EdgeS002G022082E0AtanH3 q11EdgeS002G022082E0AtanH2 q11EdgeS002G022082E0AtanH3_exact hBridge33
private theorem root158SharedFracBridge_dd3d94228da14993 : q11EdgeS002G022082E0AtanH1 = N3.frac (291047890750555430117828827012098879457938038128219404263448589228747951266034035242027715880571) (((105 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS002G022082E0AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G022082E0AtanH1_exact : hsum (-q11EdgeS002G022082E0AtanDown ^ 2) 1 5 = q11EdgeS002G022082E0AtanH1 := by
  have hBridge1 : q11EdgeS002G022082E0AtanDown = N3.frac (41230211781) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (41230211781 : Int) * (41230211781 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1699930363506111191961 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G022082E0AtanDown * q11EdgeS002G022082E0AtanDown) = N3.frac (1699930363506111191961) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G022082E0AtanDown ^ 2) = (q11EdgeS002G022082E0AtanDown * q11EdgeS002G022082E0AtanDown) := pow_two q11EdgeS002G022082E0AtanDown
  have hBridge8 : (q11EdgeS002G022082E0AtanDown ^ 2) = N3.frac (1699930363506111191961) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G022082E0AtanDown ^ 2)) = N3.frac (-1699930363506111191961) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1699930363506111191961) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G022082E0AtanH1 = N3.frac (291047890750555430117828827012098879457938038128219404263448589228747951266034035242027715880571) (((105 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_dd3d94228da14993
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G022082E0AtanH2 = N3.frac (192475887606746749016553819849792759921898040051365219521600502162041583) (((35 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_aae03ecc5e8ca5e8
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((35 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt22 : (((35 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt23 : (-1699930363506111191961 : Int) * (192475887606746749016553819849792759921898040051365219521600502162041583 : Int) * (((35 * 2 ^ 312 : Nat) : Int) : Int) = (-327195605585498403205182292756524570133490262576405542582835196898717289345971652141377314263 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((35 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G022082E0AtanDown ^ 2)) * q11EdgeS002G022082E0AtanH2) = N3.frac (-327195605585498403205182292756524570133490262576405542582835196898717289345971652141377314263) (((35 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((35 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt27 : (((105 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 105 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 104)
  have hInt28 : ((1 : Int) * ((35 * 2 ^ 312 : Nat) : Int) + (-327195605585498403205182292756524570133490262576405542582835196898717289345971652141377314263 : Int) * 3) * (((105 * 2 ^ 312 : Nat) : Int) : Int) = (291047890750555430117828827012098879457938038128219404263448589228747951266034035242027715880571 : Int) * 3 * ((35 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G022082E0AtanDown ^ 2)) * q11EdgeS002G022082E0AtanH2)) = N3.frac (291047890750555430117828827012098879457938038128219404263448589228747951266034035242027715880571) (((105 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((105 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 105 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 104)
  have hInt31 : (((105 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 105 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 104)
  have hInt32 : (291047890750555430117828827012098879457938038128219404263448589228747951266034035242027715880571 : Int) * ((105 * 2 ^ 312 : Nat) : Int) = (291047890750555430117828827012098879457938038128219404263448589228747951266034035242027715880571 : Int) * ((105 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G022082E0AtanDown ^ 2)) * q11EdgeS002G022082E0AtanH2)) = q11EdgeS002G022082E0AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G022082E0AtanDown ^ 2) 1 4 q11EdgeS002G022082E0AtanH2 q11EdgeS002G022082E0AtanH1 q11EdgeS002G022082E0AtanH2_exact hBridge33
private theorem root158SharedFracBridge_cd2b4ef2866f7fda : q11EdgeS002G022082E0AtanH0 = N3.frac (88095573497683207225612609688876935976756854069030046759379656260189827872957024756767215013441391951045451019110171263) (((35 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS002G022082E0AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G022082E0AtanH0_exact : hsum (-q11EdgeS002G022082E0AtanDown ^ 2) 0 6 = q11EdgeS002G022082E0AtanH0 := by
  have hBridge1 : q11EdgeS002G022082E0AtanDown = N3.frac (41230211781) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (41230211781 : Int) * (41230211781 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1699930363506111191961 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G022082E0AtanDown * q11EdgeS002G022082E0AtanDown) = N3.frac (1699930363506111191961) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G022082E0AtanDown ^ 2) = (q11EdgeS002G022082E0AtanDown * q11EdgeS002G022082E0AtanDown) := pow_two q11EdgeS002G022082E0AtanDown
  have hBridge8 : (q11EdgeS002G022082E0AtanDown ^ 2) = N3.frac (1699930363506111191961) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G022082E0AtanDown ^ 2)) = N3.frac (-1699930363506111191961) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1699930363506111191961) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G022082E0AtanH0 = N3.frac (88095573497683207225612609688876935976756854069030046759379656260189827872957024756767215013441391951045451019110171263) (((35 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_cd2b4ef2866f7fda
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G022082E0AtanH1 = N3.frac (291047890750555430117828827012098879457938038128219404263448589228747951266034035242027715880571) (((105 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_dd3d94228da14993
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((105 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 105 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 104)
  have hInt22 : (((35 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt23 : (-1699930363506111191961 : Int) * (291047890750555430117828827012098879457938038128219404263448589228747951266034035242027715880571 : Int) * (((35 * 2 ^ 390 : Nat) : Int) : Int) = (-164920382240426209892440135444758946621761896812553776824520965320588895196727012800741397500819084361395679177096577 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((105 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G022082E0AtanDown ^ 2)) * q11EdgeS002G022082E0AtanH1) = N3.frac (-164920382240426209892440135444758946621761896812553776824520965320588895196727012800741397500819084361395679177096577) (((35 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((35 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt27 : (((35 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt28 : ((1 : Int) * ((35 * 2 ^ 390 : Nat) : Int) + (-164920382240426209892440135444758946621761896812553776824520965320588895196727012800741397500819084361395679177096577 : Int) * 1) * (((35 * 2 ^ 390 : Nat) : Int) : Int) = (88095573497683207225612609688876935976756854069030046759379656260189827872957024756767215013441391951045451019110171263 : Int) * 1 * ((35 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G022082E0AtanDown ^ 2)) * q11EdgeS002G022082E0AtanH1)) = N3.frac (88095573497683207225612609688876935976756854069030046759379656260189827872957024756767215013441391951045451019110171263) (((35 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((35 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt31 : (((35 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt32 : (88095573497683207225612609688876935976756854069030046759379656260189827872957024756767215013441391951045451019110171263 : Int) * ((35 * 2 ^ 390 : Nat) : Int) = (88095573497683207225612609688876935976756854069030046759379656260189827872957024756767215013441391951045451019110171263 : Int) * ((35 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G022082E0AtanDown ^ 2)) * q11EdgeS002G022082E0AtanH1)) = q11EdgeS002G022082E0AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G022082E0AtanDown ^ 2) 0 5 q11EdgeS002G022082E0AtanH1 q11EdgeS002G022082E0AtanH0 q11EdgeS002G022082E0AtanH1_exact hBridge33
theorem q11EdgeS002G022082E0AtanP0_exact : (q11EdgeS002G022082E0AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G022082E0AtanP0 := by
  have hBridge1 : q11EdgeS002G022082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G022082E0AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_eacb2e9481229c0b : q11EdgeS002G022082E0AtanP1 = N3.frac (1699930363506111191961) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS002G022082E0AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G022082E0AtanP1_exact : (q11EdgeS002G022082E0AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G022082E0AtanP1 := by
  have hBridge1 : q11EdgeS002G022082E0AtanP1 = N3.frac (1699930363506111191961) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_eacb2e9481229c0b
  have hBridge2 : q11EdgeS002G022082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G022082E0AtanDown = N3.frac (41230211781) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (41230211781 : Int) * (41230211781 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1699930363506111191961 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G022082E0AtanDown * q11EdgeS002G022082E0AtanDown) = N3.frac (1699930363506111191961) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G022082E0AtanDown ^ 2) = (q11EdgeS002G022082E0AtanDown * q11EdgeS002G022082E0AtanDown) := pow_two q11EdgeS002G022082E0AtanDown
  have hBridge10 : (q11EdgeS002G022082E0AtanDown ^ 2) = N3.frac (1699930363506111191961) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1699930363506111191961 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1699930363506111191961 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G022082E0AtanP0 * (q11EdgeS002G022082E0AtanDown ^ 2)) = N3.frac (1699930363506111191961) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1699930363506111191961 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (1699930363506111191961 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G022082E0AtanP0 * (q11EdgeS002G022082E0AtanDown ^ 2)) = q11EdgeS002G022082E0AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G022082E0AtanDown ^ 2) 0 q11EdgeS002G022082E0AtanP0 q11EdgeS002G022082E0AtanP1 q11EdgeS002G022082E0AtanP0_exact hBridge19
private theorem root158SharedFracBridge_d0732db2650872de : q11EdgeS002G022082E0AtanP2 = N3.frac (2889763240770019333793399362314184191025521) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS002G022082E0AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G022082E0AtanP2_exact : (q11EdgeS002G022082E0AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G022082E0AtanP2 := by
  have hBridge1 : q11EdgeS002G022082E0AtanP2 = N3.frac (2889763240770019333793399362314184191025521) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_d0732db2650872de
  have hBridge2 : q11EdgeS002G022082E0AtanP1 = N3.frac (1699930363506111191961) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_eacb2e9481229c0b
  have hBridge3 : q11EdgeS002G022082E0AtanDown = N3.frac (41230211781) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (41230211781 : Int) * (41230211781 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1699930363506111191961 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G022082E0AtanDown * q11EdgeS002G022082E0AtanDown) = N3.frac (1699930363506111191961) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G022082E0AtanDown ^ 2) = (q11EdgeS002G022082E0AtanDown * q11EdgeS002G022082E0AtanDown) := pow_two q11EdgeS002G022082E0AtanDown
  have hBridge10 : (q11EdgeS002G022082E0AtanDown ^ 2) = N3.frac (1699930363506111191961) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1699930363506111191961 : Int) * (1699930363506111191961 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (2889763240770019333793399362314184191025521 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G022082E0AtanP1 * (q11EdgeS002G022082E0AtanDown ^ 2)) = N3.frac (2889763240770019333793399362314184191025521) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2889763240770019333793399362314184191025521 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (2889763240770019333793399362314184191025521 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G022082E0AtanP1 * (q11EdgeS002G022082E0AtanDown ^ 2)) = q11EdgeS002G022082E0AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G022082E0AtanDown ^ 2) 1 q11EdgeS002G022082E0AtanP1 q11EdgeS002G022082E0AtanP2 q11EdgeS002G022082E0AtanP1_exact hBridge19
private theorem root158SharedFracBridge_227cf8fb0e8a5158 : q11EdgeS002G022082E0AtanP3 = N3.frac (4912396276328776883883628261481912130873804320091351952281036681) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS002G022082E0AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G022082E0AtanP3_exact : (q11EdgeS002G022082E0AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G022082E0AtanP3 := by
  have hBridge1 : q11EdgeS002G022082E0AtanP3 = N3.frac (4912396276328776883883628261481912130873804320091351952281036681) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_227cf8fb0e8a5158
  have hBridge2 : q11EdgeS002G022082E0AtanP2 = N3.frac (2889763240770019333793399362314184191025521) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_d0732db2650872de
  have hBridge3 : q11EdgeS002G022082E0AtanDown = N3.frac (41230211781) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (41230211781 : Int) * (41230211781 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1699930363506111191961 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G022082E0AtanDown * q11EdgeS002G022082E0AtanDown) = N3.frac (1699930363506111191961) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G022082E0AtanDown ^ 2) = (q11EdgeS002G022082E0AtanDown * q11EdgeS002G022082E0AtanDown) := pow_two q11EdgeS002G022082E0AtanDown
  have hBridge10 : (q11EdgeS002G022082E0AtanDown ^ 2) = N3.frac (1699930363506111191961) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2889763240770019333793399362314184191025521 : Int) * (1699930363506111191961 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (4912396276328776883883628261481912130873804320091351952281036681 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G022082E0AtanP2 * (q11EdgeS002G022082E0AtanDown ^ 2)) = N3.frac (4912396276328776883883628261481912130873804320091351952281036681) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4912396276328776883883628261481912130873804320091351952281036681 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (4912396276328776883883628261481912130873804320091351952281036681 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G022082E0AtanP2 * (q11EdgeS002G022082E0AtanDown ^ 2)) = q11EdgeS002G022082E0AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G022082E0AtanDown ^ 2) 2 q11EdgeS002G022082E0AtanP2 q11EdgeS002G022082E0AtanP3 q11EdgeS002G022082E0AtanP2_exact hBridge19
private theorem root158SharedFracBridge_40c1d97475271b84 : q11EdgeS002G022082E0AtanP4 = N3.frac (8350731587705644730363840238125572196802446417841866650313966680125565070477673321441) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS002G022082E0AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G022082E0AtanP4_exact : (q11EdgeS002G022082E0AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G022082E0AtanP4 := by
  have hBridge1 : q11EdgeS002G022082E0AtanP4 = N3.frac (8350731587705644730363840238125572196802446417841866650313966680125565070477673321441) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_40c1d97475271b84
  have hBridge2 : q11EdgeS002G022082E0AtanP3 = N3.frac (4912396276328776883883628261481912130873804320091351952281036681) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_227cf8fb0e8a5158
  have hBridge3 : q11EdgeS002G022082E0AtanDown = N3.frac (41230211781) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (41230211781 : Int) * (41230211781 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1699930363506111191961 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G022082E0AtanDown * q11EdgeS002G022082E0AtanDown) = N3.frac (1699930363506111191961) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G022082E0AtanDown ^ 2) = (q11EdgeS002G022082E0AtanDown * q11EdgeS002G022082E0AtanDown) := pow_two q11EdgeS002G022082E0AtanDown
  have hBridge10 : (q11EdgeS002G022082E0AtanDown ^ 2) = N3.frac (1699930363506111191961) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4912396276328776883883628261481912130873804320091351952281036681 : Int) * (1699930363506111191961 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (8350731587705644730363840238125572196802446417841866650313966680125565070477673321441 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G022082E0AtanP3 * (q11EdgeS002G022082E0AtanDown ^ 2)) = N3.frac (8350731587705644730363840238125572196802446417841866650313966680125565070477673321441) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8350731587705644730363840238125572196802446417841866650313966680125565070477673321441 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (8350731587705644730363840238125572196802446417841866650313966680125565070477673321441 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G022082E0AtanP3 * (q11EdgeS002G022082E0AtanDown ^ 2)) = q11EdgeS002G022082E0AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G022082E0AtanDown ^ 2) 3 q11EdgeS002G022082E0AtanP3 q11EdgeS002G022082E0AtanP4 q11EdgeS002G022082E0AtanP3_exact hBridge19
private theorem root158SharedFracBridge_9ddb73127ba60a0e : q11EdgeS002G022082E0AtanP5 = N3.frac (14195662183430421701236517925763252016224197599288821480840597230115372767201619539680737029435474408135801) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS002G022082E0AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G022082E0AtanP5_exact : (q11EdgeS002G022082E0AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G022082E0AtanP5 := by
  have hBridge1 : q11EdgeS002G022082E0AtanP5 = N3.frac (14195662183430421701236517925763252016224197599288821480840597230115372767201619539680737029435474408135801) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_9ddb73127ba60a0e
  have hBridge2 : q11EdgeS002G022082E0AtanP4 = N3.frac (8350731587705644730363840238125572196802446417841866650313966680125565070477673321441) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_40c1d97475271b84
  have hBridge3 : q11EdgeS002G022082E0AtanDown = N3.frac (41230211781) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (41230211781 : Int) * (41230211781 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1699930363506111191961 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G022082E0AtanDown * q11EdgeS002G022082E0AtanDown) = N3.frac (1699930363506111191961) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G022082E0AtanDown ^ 2) = (q11EdgeS002G022082E0AtanDown * q11EdgeS002G022082E0AtanDown) := pow_two q11EdgeS002G022082E0AtanDown
  have hBridge10 : (q11EdgeS002G022082E0AtanDown ^ 2) = N3.frac (1699930363506111191961) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (8350731587705644730363840238125572196802446417841866650313966680125565070477673321441 : Int) * (1699930363506111191961 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (14195662183430421701236517925763252016224197599288821480840597230115372767201619539680737029435474408135801 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G022082E0AtanP4 * (q11EdgeS002G022082E0AtanDown ^ 2)) = N3.frac (14195662183430421701236517925763252016224197599288821480840597230115372767201619539680737029435474408135801) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (14195662183430421701236517925763252016224197599288821480840597230115372767201619539680737029435474408135801 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (14195662183430421701236517925763252016224197599288821480840597230115372767201619539680737029435474408135801 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G022082E0AtanP4 * (q11EdgeS002G022082E0AtanDown ^ 2)) = q11EdgeS002G022082E0AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G022082E0AtanDown ^ 2) 4 q11EdgeS002G022082E0AtanP4 q11EdgeS002G022082E0AtanP5 q11EdgeS002G022082E0AtanP4_exact hBridge19
private theorem root158SharedFracBridge_e822e6957cf7d7da : q11EdgeS002G022082E0AtanP6 = N3.frac (24131637175688832856157734017520427566989664902965639999354414080097995948402169915035618834193233651058080642864884240067495761) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS002G022082E0AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G022082E0AtanP6_exact : (q11EdgeS002G022082E0AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G022082E0AtanP6 := by
  have hBridge1 : q11EdgeS002G022082E0AtanP6 = N3.frac (24131637175688832856157734017520427566989664902965639999354414080097995948402169915035618834193233651058080642864884240067495761) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_e822e6957cf7d7da
  have hBridge2 : q11EdgeS002G022082E0AtanP5 = N3.frac (14195662183430421701236517925763252016224197599288821480840597230115372767201619539680737029435474408135801) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_9ddb73127ba60a0e
  have hBridge3 : q11EdgeS002G022082E0AtanDown = N3.frac (41230211781) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (41230211781 : Int) * (41230211781 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1699930363506111191961 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G022082E0AtanDown * q11EdgeS002G022082E0AtanDown) = N3.frac (1699930363506111191961) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G022082E0AtanDown ^ 2) = (q11EdgeS002G022082E0AtanDown * q11EdgeS002G022082E0AtanDown) := pow_two q11EdgeS002G022082E0AtanDown
  have hBridge10 : (q11EdgeS002G022082E0AtanDown ^ 2) = N3.frac (1699930363506111191961) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (14195662183430421701236517925763252016224197599288821480840597230115372767201619539680737029435474408135801 : Int) * (1699930363506111191961 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (24131637175688832856157734017520427566989664902965639999354414080097995948402169915035618834193233651058080642864884240067495761 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G022082E0AtanP5 * (q11EdgeS002G022082E0AtanDown ^ 2)) = N3.frac (24131637175688832856157734017520427566989664902965639999354414080097995948402169915035618834193233651058080642864884240067495761) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (24131637175688832856157734017520427566989664902965639999354414080097995948402169915035618834193233651058080642864884240067495761 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (24131637175688832856157734017520427566989664902965639999354414080097995948402169915035618834193233651058080642864884240067495761 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G022082E0AtanP5 * (q11EdgeS002G022082E0AtanDown ^ 2)) = q11EdgeS002G022082E0AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G022082E0AtanDown ^ 2) 5 q11EdgeS002G022082E0AtanP5 q11EdgeS002G022082E0AtanP6 q11EdgeS002G022082E0AtanP5_exact hBridge19
def q11EdgeS002G022082E0AtanSeries : QI := ⟨((14270942845807012074333279286970610369838501491272264658272688237865657170082927730976496071077324642134755804323952336496770614925777746983997046542730081 : Rat) / (455 * 2 ^ 507)), ((14270942845980469854602065891372142862120789016930557178463064200687239120950982353627719824719618757095065297756920143055342450894912499325205990973996191 : Rat) / (455 * 2 ^ 507))⟩
def q11EdgeS002G022082E0AtanShifted : QI := ⟨((14270942845807012074333279286970610369838501491272264658272688237865657170082927730976496071077324642134755804323952336496770614925777746983997046542730081 : Rat) / (455 * 2 ^ 507)), ((14270942845980469854602065891372142862120789016930557178463064200687239120950982353627719824719618757095065297756920143055342450894912499325205990973996191 : Rat) / (455 * 2 ^ 507))⟩
def q11EdgeS002G022082E0AtanPositive : QI := ⟨((5439552937262442531924738126893836875206478367267327517389724812801036118860393266452417730159685068024632400512563699025359200593170155359113565122469797152636883910429 : Rat) / (8678436279296875 * 2 ^ 507)), ((5439552937265750976543382802137612986901388957732386595478787734832997987481563101906229717371967922969668673406817832194932222260404199339122510769469689129129370239203 : Rat) / (8678436279296875 * 2 ^ 507))⟩
def q11EdgeS002G022082E0AtanValue : QI := ⟨((1644802485195 : Rat) / 1099511627776), ((1644802485197 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_05190da48207616c : q11EdgeS002G022082E0AtanSeries.lo = N3.frac (14270942845807012074333279286970610369838501491272264658272688237865657170082927730976496071077324642134755804323952336496770614925777746983997046542730081) (((455 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G022082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_6eda72b506304f5b : q11EdgeS002G022082E0AtanSeries.hi = N3.frac (14270942845980469854602065891372142862120789016930557178463064200687239120950982353627719824719618757095065297756920143055342450894912499325205990973996191) (((455 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G022082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G022082E0AtanSeries_exact : atser q11EdgeS002G022082E0AtanRatio = q11EdgeS002G022082E0AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G022082E0AtanRatio q11EdgeS002G022082E0AtanDown q11EdgeS002G022082E0AtanUp q11EdgeS002G022082E0AtanH0 q11EdgeS002G022082E0AtanP6 q11EdgeS002G022082E0AtanSeries
    q11EdgeS002G022082E0AtanDown_exact q11EdgeS002G022082E0AtanUp_exact q11EdgeS002G022082E0AtanH0_exact q11EdgeS002G022082E0AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G022082E0AtanDown = N3.frac (41230211781) (549755813888) := rfl
  have hBridge5 : q11EdgeS002G022082E0AtanUp = N3.frac (82460423563) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G022082E0AtanH0 = N3.frac (88095573497683207225612609688876935976756854069030046759379656260189827872957024756767215013441391951045451019110171263) (((35 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_cd2b4ef2866f7fda
  have hBridge7 : q11EdgeS002G022082E0AtanP6 = N3.frac (24131637175688832856157734017520427566989664902965639999354414080097995948402169915035618834193233651058080642864884240067495761) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_e822e6957cf7d7da
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (41230211781 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 41230211781 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G022082E0AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((35 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt14 : (((35 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt15 : (41230211781 : Int) * (88095573497683207225612609688876935976756854069030046759379656260189827872957024756767215013441391951045451019110171263 : Int) * (((35 * 2 ^ 429 : Nat) : Int) : Int) = (3632199152278129546759317344936488590368063186809420421141555975790609042463954893433172287921751351773032729874574639344670249403 : Int) * 549755813888 * ((35 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G022082E0AtanDown * q11EdgeS002G022082E0AtanH0) = N3.frac (3632199152278129546759317344936488590368063186809420421141555975790609042463954893433172287921751351773032729874574639344670249403) (((35 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (41230211781 : Int) * (24131637175688832856157734017520427566989664902965639999354414080097995948402169915035618834193233651058080642864884240067495761 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (994952511375903283216094483483435193080654448587496152139587195799608670186301414156865340692179347710340519636695803786032095960349760341 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G022082E0AtanDown * q11EdgeS002G022082E0AtanP6) = N3.frac (994952511375903283216094483483435193080654448587496152139587195799608670186301414156865340692179347710340519636695803786032095960349760341) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (994952511375903283216094483483435193080654448587496152139587195799608670186301414156865340692179347710340519636695803786032095960349760341 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (994952511375903283216094483483435193080654448587496152139587195799608670186301414156865340692179347710340519636695803786032095960349760341 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G022082E0AtanDown * q11EdgeS002G022082E0AtanP6) / (13 : Rat)) = N3.frac (994952511375903283216094483483435193080654448587496152139587195799608670186301414156865340692179347710340519636695803786032095960349760341) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((35 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((455 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt32 : ((3632199152278129546759317344936488590368063186809420421141555975790609042463954893433172287921751351773032729874574639344670249403 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (994952511375903283216094483483435193080654448587496152139587195799608670186301414156865340692179347710340519636695803786032095960349760341 : Int) * ((35 * 2 ^ 429 : Nat) : Int)) * (((455 * 2 ^ 507 : Nat) : Int) : Int) = (14270942845807012074333279286970610369838501491272264658272688237865657170082927730976496071077324642134755804323952336496770614925777746983997046542730081 : Int) * ((35 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G022082E0AtanDown * q11EdgeS002G022082E0AtanH0) - ((q11EdgeS002G022082E0AtanDown * q11EdgeS002G022082E0AtanP6) / (13 : Rat))) = N3.frac (14270942845807012074333279286970610369838501491272264658272688237865657170082927730976496071077324642134755804323952336496770614925777746983997046542730081) (((455 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((35 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((455 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt37 : ((3632199152278129546759317344936488590368063186809420421141555975790609042463954893433172287921751351773032729874574639344670249403 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (994952511375903283216094483483435193080654448587496152139587195799608670186301414156865340692179347710340519636695803786032095960349760341 : Int) * ((35 * 2 ^ 429 : Nat) : Int)) * (((455 * 2 ^ 507 : Nat) : Int) : Int) = (14270942845807081721009075600200435496452345331735780304084089362596306941186633703583409112176315622708604256878292060333145183632042769230714271025953951 : Int) * ((35 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G022082E0AtanDown * q11EdgeS002G022082E0AtanH0) + ((q11EdgeS002G022082E0AtanDown * q11EdgeS002G022082E0AtanP6) / (13 : Rat))) = N3.frac (14270942845807081721009075600200435496452345331735780304084089362596306941186633703583409112176315622708604256878292060333145183632042769230714271025953951) (((455 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((82460423563 : Int) * 549755813888 - (41230211781 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS002G022082E0AtanUp - q11EdgeS002G022082E0AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((455 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((455 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt47 : ((14270942845807081721009075600200435496452345331735780304084089362596306941186633703583409112176315622708604256878292060333145183632042769230714271025953951 : Int) * 1099511627776 + (1 : Int) * ((455 * 2 ^ 507 : Nat) : Int)) * (((455 * 2 ^ 507 : Nat) : Int) : Int) = (14270942845980469854602065891372142862120789016930557178463064200687239120950982353627719824719618757095065297756920143055342450894912499325205990973996191 : Int) * ((455 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G022082E0AtanDown * q11EdgeS002G022082E0AtanH0) + ((q11EdgeS002G022082E0AtanDown * q11EdgeS002G022082E0AtanP6) / (13 : Rat))) + (q11EdgeS002G022082E0AtanUp - q11EdgeS002G022082E0AtanDown)) = N3.frac (14270942845980469854602065891372142862120789016930557178463064200687239120950982353627719824719618757095065297756920143055342450894912499325205990973996191) (((455 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G022082E0AtanSeries.lo = N3.frac (14270942845807012074333279286970610369838501491272264658272688237865657170082927730976496071077324642134755804323952336496770614925777746983997046542730081) (((455 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_05190da48207616c
  have hBridge52 : q11EdgeS002G022082E0AtanSeries.hi = N3.frac (14270942845980469854602065891372142862120789016930557178463064200687239120950982353627719824719618757095065297756920143055342450894912499325205990973996191) (((455 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_6eda72b506304f5b
  have hInt53 : (((455 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt54 : (((455 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt55 : (14270942845807012074333279286970610369838501491272264658272688237865657170082927730976496071077324642134755804323952336496770614925777746983997046542730081 : Int) * ((455 * 2 ^ 507 : Nat) : Int) = (14270942845807012074333279286970610369838501491272264658272688237865657170082927730976496071077324642134755804323952336496770614925777746983997046542730081 : Int) * ((455 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G022082E0AtanDown * q11EdgeS002G022082E0AtanH0) - ((q11EdgeS002G022082E0AtanDown * q11EdgeS002G022082E0AtanP6) / (13 : Rat))) = q11EdgeS002G022082E0AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((455 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt58 : (((455 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt59 : (14270942845980469854602065891372142862120789016930557178463064200687239120950982353627719824719618757095065297756920143055342450894912499325205990973996191 : Int) * ((455 * 2 ^ 507 : Nat) : Int) = (14270942845980469854602065891372142862120789016930557178463064200687239120950982353627719824719618757095065297756920143055342450894912499325205990973996191 : Int) * ((455 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G022082E0AtanDown * q11EdgeS002G022082E0AtanH0) + ((q11EdgeS002G022082E0AtanDown * q11EdgeS002G022082E0AtanP6) / (13 : Rat))) + (q11EdgeS002G022082E0AtanUp - q11EdgeS002G022082E0AtanDown)) = q11EdgeS002G022082E0AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_8c44e1d2a7e2981e : q11EdgeS002G022082E0AtanShifted.lo = N3.frac (14270942845807012074333279286970610369838501491272264658272688237865657170082927730976496071077324642134755804323952336496770614925777746983997046542730081) (((455 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G022082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_4f804662cacbcfdc : q11EdgeS002G022082E0AtanShifted.hi = N3.frac (14270942845980469854602065891372142862120789016930557178463064200687239120950982353627719824719618757095065297756920143055342450894912499325205990973996191) (((455 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G022082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G022082E0AtanShifted_exact : atanS q11EdgeS002G022082E0AtanReduced = q11EdgeS002G022082E0AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G022082E0AtanReduced q11EdgeS002G022082E0AtanRatio q11EdgeS002G022082E0AtanIndex q11EdgeS002G022082E0AtanSeries q11EdgeS002G022082E0AtanShifted
    q11EdgeS002G022082E0AtanIndex_exact q11EdgeS002G022082E0AtanRatio_exact q11EdgeS002G022082E0AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G022082E0AtanSeries.lo = N3.frac (14270942845807012074333279286970610369838501491272264658272688237865657170082927730976496071077324642134755804323952336496770614925777746983997046542730081) (((455 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_05190da48207616c
  have hBridge5 : q11EdgeS002G022082E0AtanSeries.hi = N3.frac (14270942845980469854602065891372142862120789016930557178463064200687239120950982353627719824719618757095065297756920143055342450894912499325205990973996191) (((455 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_6eda72b506304f5b
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((455 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt8 : (((455 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt9 : ((0 : Int) * ((455 * 2 ^ 507 : Nat) : Int) + (14270942845807012074333279286970610369838501491272264658272688237865657170082927730976496071077324642134755804323952336496770614925777746983997046542730081 : Int) * 1) * (((455 * 2 ^ 507 : Nat) : Int) : Int) = (14270942845807012074333279286970610369838501491272264658272688237865657170082927730976496071077324642134755804323952336496770614925777746983997046542730081 : Int) * 1 * ((455 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G022082E0AtanSeries.lo) = N3.frac (14270942845807012074333279286970610369838501491272264658272688237865657170082927730976496071077324642134755804323952336496770614925777746983997046542730081) (((455 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((455 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt13 : (((455 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt14 : ((0 : Int) * ((455 * 2 ^ 507 : Nat) : Int) + (14270942845980469854602065891372142862120789016930557178463064200687239120950982353627719824719618757095065297756920143055342450894912499325205990973996191 : Int) * 1) * (((455 * 2 ^ 507 : Nat) : Int) : Int) = (14270942845980469854602065891372142862120789016930557178463064200687239120950982353627719824719618757095065297756920143055342450894912499325205990973996191 : Int) * 1 * ((455 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G022082E0AtanSeries.hi) = N3.frac (14270942845980469854602065891372142862120789016930557178463064200687239120950982353627719824719618757095065297756920143055342450894912499325205990973996191) (((455 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G022082E0AtanShifted.lo = N3.frac (14270942845807012074333279286970610369838501491272264658272688237865657170082927730976496071077324642134755804323952336496770614925777746983997046542730081) (((455 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_8c44e1d2a7e2981e
  have hBridge17 : q11EdgeS002G022082E0AtanShifted.hi = N3.frac (14270942845980469854602065891372142862120789016930557178463064200687239120950982353627719824719618757095065297756920143055342450894912499325205990973996191) (((455 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_4f804662cacbcfdc
  have hInt18 : (((455 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt19 : (((455 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt20 : (14270942845807012074333279286970610369838501491272264658272688237865657170082927730976496071077324642134755804323952336496770614925777746983997046542730081 : Int) * ((455 * 2 ^ 507 : Nat) : Int) = (14270942845807012074333279286970610369838501491272264658272688237865657170082927730976496071077324642134755804323952336496770614925777746983997046542730081 : Int) * ((455 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G022082E0AtanSeries.lo) = q11EdgeS002G022082E0AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((455 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt23 : (((455 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt24 : (14270942845980469854602065891372142862120789016930557178463064200687239120950982353627719824719618757095065297756920143055342450894912499325205990973996191 : Int) * ((455 * 2 ^ 507 : Nat) : Int) = (14270942845980469854602065891372142862120789016930557178463064200687239120950982353627719824719618757095065297756920143055342450894912499325205990973996191 : Int) * ((455 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G022082E0AtanSeries.hi) = q11EdgeS002G022082E0AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G022082E0AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_820921486ecdf350 : q11EdgeS002G022082E0AtanPositive.lo = N3.frac (5439552937262442531924738126893836875206478367267327517389724812801036118860393266452417730159685068024632400512563699025359200593170155359113565122469797152636883910429) (((8678436279296875 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G022082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_6e294f8b85dc7b54 : q11EdgeS002G022082E0AtanPositive.hi = N3.frac (5439552937265750976543382802137612986901388957732386595478787734832997987481563101906229717371967922969668673406817832194932222260404199339122510769469689129129370239203) (((8678436279296875 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G022082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G022082E0AtanPositive_exact : atanP q11EdgeS002G022082E0AtanMagnitude = q11EdgeS002G022082E0AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G022082E0AtanMagnitude q11EdgeS002G022082E0AtanReduced q11EdgeS002G022082E0AtanShifted q11EdgeS002G022082E0AtanPositive
    q11EdgeS002G022082E0AtanReduced_exact q11EdgeS002G022082E0AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G022082E0AtanMagnitude = N3.frac (12027339209819199267089) (902018187450000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (902018187450000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 902018187449999999999 rfl
  have hInt7 : (1 : Int) * 902018187450000000000 < (12027339209819199267089 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11125321022369199267088 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G022082E0AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G022082E0AtanShifted.lo = N3.frac (14270942845807012074333279286970610369838501491272264658272688237865657170082927730976496071077324642134755804323952336496770614925777746983997046542730081) (((455 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_8c44e1d2a7e2981e
  have hBridge24 : q11EdgeS002G022082E0AtanShifted.hi = N3.frac (14270942845980469854602065891372142862120789016930557178463064200687239120950982353627719824719618757095065297756920143055342450894912499325205990973996191) (((455 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_4f804662cacbcfdc
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((455 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt32 : (((8678436279296875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt33 : ((157079632679489661923 : Int) * ((455 * 2 ^ 507 : Nat) : Int) - (14270942845980469854602065891372142862120789016930557178463064200687239120950982353627719824719618757095065297756920143055342450894912499325205990973996191 : Int) * 100000000000000000000) * (((8678436279296875 * 2 ^ 507 : Nat) : Int) : Int) = (5439552937262442531924738126893836875206478367267327517389724812801036118860393266452417730159685068024632400512563699025359200593170155359113565122469797152636883910429 : Int) * 100000000000000000000 * ((455 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G022082E0AtanShifted.hi) = N3.frac (5439552937262442531924738126893836875206478367267327517389724812801036118860393266452417730159685068024632400512563699025359200593170155359113565122469797152636883910429) (((8678436279296875 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((455 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt42 : (((8678436279296875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt43 : ((314159265358979323847 : Int) * ((455 * 2 ^ 507 : Nat) : Int) - (14270942845807012074333279286970610369838501491272264658272688237865657170082927730976496071077324642134755804323952336496770614925777746983997046542730081 : Int) * 200000000000000000000) * (((8678436279296875 * 2 ^ 507 : Nat) : Int) : Int) = (5439552937265750976543382802137612986901388957732386595478787734832997987481563101906229717371967922969668673406817832194932222260404199339122510769469689129129370239203 : Int) * 200000000000000000000 * ((455 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G022082E0AtanShifted.lo) = N3.frac (5439552937265750976543382802137612986901388957732386595478787734832997987481563101906229717371967922969668673406817832194932222260404199339122510769469689129129370239203) (((8678436279296875 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G022082E0AtanPositive.lo = N3.frac (5439552937262442531924738126893836875206478367267327517389724812801036118860393266452417730159685068024632400512563699025359200593170155359113565122469797152636883910429) (((8678436279296875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_820921486ecdf350
  have hBridge46 : q11EdgeS002G022082E0AtanPositive.hi = N3.frac (5439552937265750976543382802137612986901388957732386595478787734832997987481563101906229717371967922969668673406817832194932222260404199339122510769469689129129370239203) (((8678436279296875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_6e294f8b85dc7b54
  have hInt47 : (((8678436279296875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt48 : (((8678436279296875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt49 : (5439552937262442531924738126893836875206478367267327517389724812801036118860393266452417730159685068024632400512563699025359200593170155359113565122469797152636883910429 : Int) * ((8678436279296875 * 2 ^ 507 : Nat) : Int) = (5439552937262442531924738126893836875206478367267327517389724812801036118860393266452417730159685068024632400512563699025359200593170155359113565122469797152636883910429 : Int) * ((8678436279296875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G022082E0AtanShifted.hi) = q11EdgeS002G022082E0AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((8678436279296875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt52 : (((8678436279296875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt53 : (5439552937265750976543382802137612986901388957732386595478787734832997987481563101906229717371967922969668673406817832194932222260404199339122510769469689129129370239203 : Int) * ((8678436279296875 * 2 ^ 507 : Nat) : Int) = (5439552937265750976543382802137612986901388957732386595478787734832997987481563101906229717371967922969668673406817832194932222260404199339122510769469689129129370239203 : Int) * ((8678436279296875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G022082E0AtanShifted.lo) = q11EdgeS002G022082E0AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G022082E0AtanValue_exact : atanI q11EdgeS002G022082E0AtanArgument = q11EdgeS002G022082E0AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G022082E0AtanArgument q11EdgeS002G022082E0AtanMagnitude q11EdgeS002G022082E0AtanPositive q11EdgeS002G022082E0AtanValue
    q11EdgeS002G022082E0AtanMagnitude_exact q11EdgeS002G022082E0AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G022082E0AtanArgument = N3.frac (12027339209819199267089) (902018187450000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (902018187450000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 902018187449999999999 rfl
  have hInt7 : (0 : Int) * 902018187450000000000 ≤ (12027339209819199267089 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12027339209819199267089 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G022082E0AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G022082E0AtanPositive.lo = N3.frac (5439552937262442531924738126893836875206478367267327517389724812801036118860393266452417730159685068024632400512563699025359200593170155359113565122469797152636883910429) (((8678436279296875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_820921486ecdf350
  have hBridge10 : q11EdgeS002G022082E0AtanPositive.hi = N3.frac (5439552937265750976543382802137612986901388957732386595478787734832997987481563101906229717371967922969668673406817832194932222260404199339122510769469689129129370239203) (((8678436279296875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_6e294f8b85dc7b54
  have hInt11 : 0 < ((8678436279296875 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 8678436279296875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt12 : (1644802485195 : Int) * ((8678436279296875 * 2 ^ 507 : Nat) : Int) ≤ (5439552937262442531924738126893836875206478367267327517389724812801036118860393266452417730159685068024632400512563699025359200593170155359113565122469797152636883910429 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1511028782158667517500828503028424449366425503203969619120638712761383674325535511793681484708899746584853027592707487308684520892623093934225116756310159012133972475904 rfl
  have hInt13 : (5439552937262442531924738126893836875206478367267327517389724812801036118860393266452417730159685068024632400512563699025359200593170155359113565122469797152636883910429 : Int) * 1099511627776 < ((1644802485195 : Int)+1) * ((8678436279296875 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2125183929249400233612455950234655663569541613372188777400107313810249327051727482522451064139455701422113381777506947039933281178611900790541680248489840987866027524095 rfl
  have hBridge14 : (rdn q11EdgeS002G022082E0AtanPositive.lo) = N3.frac (1644802485195) 1099511627776 := root129_rdn_cert (1644802485195 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((8678436279296875 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 8678436279296875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt16 : ((1644802485197 : Int)-1) * ((8678436279296875 * 2 ^ 507 : Nat) : Int) < (5439552937265750976543382802137612986901388957732386595478787734832997987481563101906229717371967922969668673406817832194932222260404199339122510769469689129129370239203 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1512489398803354202626706232340477953448870188339280128449260352614853146119166241515967237413867719903395296915600341195487818844197530583819037720925729395861018902527 rfl
  have hInt17 : (5439552937265750976543382802137612986901388957732386595478787734832997987481563101906229717371967922969668673406817832194932222260404199339122510769469689129129370239203 : Int) * 1099511627776 ≤ (1644802485197 : Int) * ((8678436279296875 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2123723312604713548486578220922602159487096928236878268071485673956779855258096752800165311434487728103571112454614093153129983227037464140947759283874270604138981097472 rfl
  have hBridge18 : (rup q11EdgeS002G022082E0AtanPositive.hi) = N3.frac (1644802485197) 1099511627776 := root129_rup_cert (1644802485197 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G022082E0AtanValue.lo = N3.frac (1644802485195) (1099511627776) := rfl
  have hBridge20 : q11EdgeS002G022082E0AtanValue.hi = N3.frac (1644802485197) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1644802485195 : Int) * 1099511627776 = (1644802485195 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G022082E0AtanPositive.lo) = q11EdgeS002G022082E0AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1644802485197 : Int) * 1099511627776 = (1644802485197 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G022082E0AtanPositive.hi) = q11EdgeS002G022082E0AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G022082E0 : EV := ⟨⟨((-35344950803 : Rat) / 1099511627776), ((-35344950467 : Rat) / 1099511627776)⟩, ⟨((480685537617 : Rat) / 549755813888), ((480685537687 : Rat) / 549755813888)⟩, ⟨((1644802485195 : Rat) / 1099511627776), ((1644802485197 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS002G022082E0AtU_exact : edge q11EdgeS002G022082E0U q11EdgeS002G022082Y = q11EdgeS002G022082E0 := by
  refine q11Edge082_exact q11EdgeS002G022082E0U q11EdgeS002G022082Y q11EdgeS002G022082E0LogArgument q11EdgeS002G022082E0AtanArgument q11EdgeS002G022082E0LogValue q11EdgeS002G022082E0AtanValue q11EdgeS002G022082E0
    q11EdgeS002G022082E0LogArgument_exact q11EdgeS002G022082E0AtanArgument_exact q11EdgeS002G022082E0LogValue_exact q11EdgeS002G022082E0AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G022082E0U = N3.frac (12027339209819199267089) (5031030560458060805000) := rfl
  have hBridge5 : q11EdgeS002G022082Y = N3.frac (180403637490000000) (1006206112091612161) := rfl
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
  have hInt17 : 0 < (5031030560458060805000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5031030560458060804999 rfl
  have hInt18 : (0 : Int) * 5031030560458060805000 ≤ (12027339209819199267089 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12027339209819199267089 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G022082E0U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1006206112091612161 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1006206112091612160 rfl
  have hInt22 : (0 : Int) * 1006206112091612161 ≤ (180403637490000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 180403637490000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G022082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G022082E0LogValue.lo = N3.frac (480685537617) (274877906944) := rfl
  have hBridge25 : q11EdgeS002G022082E0LogValue.hi = N3.frac (480685537687) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (480685537617 : Int) * (549755813888 : Int) = (480685537617 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G022082E0LogValue.lo) = N3.frac (480685537617) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (480685537687 : Int) * (549755813888 : Int) = (480685537687 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G022082E0LogValue.hi) = N3.frac (480685537687) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G022082E0AtanValue.lo = N3.frac (1644802485195) (1099511627776) := rfl
  have hBridge37 : q11EdgeS002G022082E0AtanValue.hi = N3.frac (1644802485197) (1099511627776) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((480685537617 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-69070276271 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G022082E0LogValue.lo) - (1 : Rat)) = N3.frac (-69070276271) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5031030560458060805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2765838300460022007942967459840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (12027339209819199267089 : Int) * (-69070276271 : Int) * (2765838300460022007942967459840000 : Int) = (-830731642027242929337837947945119 : Int) * 5031030560458060805000 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS002G022082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G022082E0LogValue.lo) - (1 : Rat))) = N3.frac (-830731642027242929337837947945119) (2765838300460022007942967459840000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1006206112091612161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8643244688937568774821773312 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (180403637490000000 : Int) * (1644802485195 : Int) * (8643244688937568774821773312 : Int) = (2318190244388827124691796875 : Int) * 1006206112091612161 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS002G022082Y * q11EdgeS002G022082E0AtanValue.lo) = N3.frac (2318190244388827124691796875) (8643244688937568774821773312) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2765838300460022007942967459840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8643244688937568774821773312 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (67459470742927366047389450240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-830731642027242929337837947945119 : Int) * 8643244688937568774821773312 + (2318190244388827124691796875 : Int) * 2765838300460022007942967459840000) * (67459470742927366047389450240000 : Int) = (-2168555215190689010645437754759 : Int) * 2765838300460022007942967459840000 * 8643244688937568774821773312 := rfl
  have hBridge57 : ((q11EdgeS002G022082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G022082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS002G022082Y * q11EdgeS002G022082E0AtanValue.lo)) = N3.frac (-2168555215190689010645437754759) (67459470742927366047389450240000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((480685537687 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-69070276201 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G022082E0LogValue.hi) - (1 : Rat)) = N3.frac (-69070276201) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5031030560458060805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2765838300460022007942967459840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (12027339209819199267089 : Int) * (-69070276201 : Int) * (2765838300460022007942967459840000 : Int) = (-830731641185329184650493999248889 : Int) * 5031030560458060805000 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS002G022082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G022082E0LogValue.hi) - (1 : Rat))) = N3.frac (-830731641185329184650493999248889) (2765838300460022007942967459840000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1006206112091612161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8643244688937568774821773312 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (180403637490000000 : Int) * (1644802485197 : Int) * (8643244688937568774821773312 : Int) = (2318190244391645931527578125 : Int) * 1006206112091612161 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS002G022082Y * q11EdgeS002G022082E0AtanValue.hi) = N3.frac (2318190244391645931527578125) (8643244688937568774821773312) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2765838300460022007942967459840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8643244688937568774821773312 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2765838300460022007942967459840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-830731641185329184650493999248889 : Int) * 8643244688937568774821773312 + (2318190244391645931527578125 : Int) * 2765838300460022007942967459840000) * (2765838300460022007942967459840000 : Int) = (-88910762980002486561668999248889 : Int) * 2765838300460022007942967459840000 * 8643244688937568774821773312 := rfl
  have hBridge77 : ((q11EdgeS002G022082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G022082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS002G022082Y * q11EdgeS002G022082E0AtanValue.hi)) = N3.frac (-88910762980002486561668999248889) (2765838300460022007942967459840000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (67459470742927366047389450240000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-35344950803 : Int) * 67459470742927366047389450240000 ≤ (-2168555215190689010645437754759 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 28737176813592427190861762134016 rfl
  have hInt80 : (-2168555215190689010645437754759 : Int) * 1099511627776 < ((-35344950803 : Int)+1) * 67459470742927366047389450240000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 38722293929334938856527688105983 rfl
  have hBridge81 : (rdn ((q11EdgeS002G022082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G022082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS002G022082Y * q11EdgeS002G022082E0AtanValue.lo))) = N3.frac (-35344950803) 1099511627776 := root129_rdn_cert (-35344950803 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2765838300460022007942967459840000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-35344950467 : Int)-1) * 2765838300460022007942967459840000 < (-88910762980002486561668999248889 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1308124948985840665517713455579135 rfl
  have hInt84 : (-88910762980002486561668999248889 : Int) * 1099511627776 ≤ (-35344950467 : Int) * 2765838300460022007942967459840000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1457713351474181342425254004260864 rfl
  have hBridge85 : (rup ((q11EdgeS002G022082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G022082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS002G022082Y * q11EdgeS002G022082E0AtanValue.hi))) = N3.frac (-35344950467) 1099511627776 := root129_rup_cert (-35344950467 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G022082E0.g.lo = N3.frac (-35344950803) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-35344950803 : Int) * 1099511627776 = (-35344950803 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G022082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G022082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS002G022082Y * q11EdgeS002G022082E0AtanValue.lo))) = q11EdgeS002G022082E0.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G022082E0.g.hi = N3.frac (-35344950467) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-35344950467 : Int) * 1099511627776 = (-35344950467 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G022082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G022082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS002G022082Y * q11EdgeS002G022082E0AtanValue.hi))) = q11EdgeS002G022082E0.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G022082E0.l.lo = N3.frac (480685537617) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (480685537617 : Int) * 549755813888 = (480685537617 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G022082E0LogValue.lo) = q11EdgeS002G022082E0.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G022082E0.l.hi = N3.frac (480685537687) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (480685537687 : Int) * 549755813888 = (480685537687 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G022082E0LogValue.hi) = q11EdgeS002G022082E0.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G022082E0.a.lo = N3.frac (1644802485195) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1644802485195 : Int) * 1099511627776 = (1644802485195 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS002G022082E0AtanValue.lo = q11EdgeS002G022082E0.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G022082E0.a.hi = N3.frac (1644802485197) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1644802485197 : Int) * 1099511627776 = (1644802485197 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS002G022082E0AtanValue.hi = q11EdgeS002G022082E0.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G022082E0_exact : edge (q11EdgeS002G022082X) q11EdgeS002G022082Y = q11EdgeS002G022082E0 := by
  rw [q11EdgeS002G022082E0U_exact]
  exact q11EdgeS002G022082E0AtU_exact

end Li2Lean.P0.Q11Data
end
