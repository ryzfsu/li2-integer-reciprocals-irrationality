/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S003G021.Coordinates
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
def q11EdgeS003G021082E2U : Rat := ((1819754225132225831921 : Rat) / 5098709782749406645000)
def q11EdgeS003G021082E2LogArgument : Rat := ((5899725298467404592824742903077200542550241 : Rat) / 25996841448704501507676213099570156025000000)
def q11EdgeS003G021082E2AtanArgument : Rat := ((1819754225132225831921 : Rat) / 1608794535850000000000)
theorem q11EdgeS003G021082E2U_exact : q11EdgeS003G021082X - 2 = q11EdgeS003G021082E2U := by
  have hBridge1 : q11EdgeS003G021082X = N3.frac (12017173790631039121921) (5098709782749406645000) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt3 : (5098709782749406645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5098709782749406645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12017173790631039121921 : Int) * 1 - (2 : Int) * 5098709782749406645000) * (5098709782749406645000 : Int) = (1819754225132225831921 : Int) * 5098709782749406645000 * 1 := rfl
  have hBridge7 : (q11EdgeS003G021082X - (2 : Rat)) = N3.frac (1819754225132225831921) (5098709782749406645000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G021082E2U = N3.frac (1819754225132225831921) (5098709782749406645000) := rfl
  have hInt9 : (5098709782749406645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5098709782749406645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1819754225132225831921 : Int) * 5098709782749406645000 = (1819754225132225831921 : Int) * 5098709782749406645000 := rfl
  have hBridge12 : (q11EdgeS003G021082X - (2 : Rat)) = q11EdgeS003G021082E2U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G021082E2LogArgument_exact : q11EdgeS003G021082E2U ^ 2 + q11EdgeS003G021082Y ^ 2 = q11EdgeS003G021082E2LogArgument := by
  have hBridge1 : q11EdgeS003G021082E2U = N3.frac (1819754225132225831921) (5098709782749406645000) := rfl
  have hInt2 : (5098709782749406645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5098709782749406645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25996841448704501507676213099570156025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1819754225132225831921 : Int) * (1819754225132225831921 : Int) * (25996841448704501507676213099570156025000000 : Int) = (3311505439886587657602242903077200542550241 : Int) * 5098709782749406645000 * 5098709782749406645000 := rfl
  have hBridge6 : (q11EdgeS003G021082E2U * q11EdgeS003G021082E2U) = N3.frac (3311505439886587657602242903077200542550241) (25996841448704501507676213099570156025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G021082E2U ^ 2) = (q11EdgeS003G021082E2U * q11EdgeS003G021082E2U) := pow_two q11EdgeS003G021082E2U
  have hBridge8 : (q11EdgeS003G021082E2U ^ 2) = N3.frac (3311505439886587657602242903077200542550241) (25996841448704501507676213099570156025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G021082Y = N3.frac (321758907170000000) (1019741956549881329) := rfl
  have hInt10 : (1019741956549881329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1019741956549881329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1039873657948180060307048523982806241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (321758907170000000 : Int) * (321758907170000000 : Int) * (1039873657948180060307048523982806241 : Int) = (103528794343232677408900000000000000 : Int) * 1019741956549881329 * 1019741956549881329 := rfl
  have hBridge14 : (q11EdgeS003G021082Y * q11EdgeS003G021082Y) = N3.frac (103528794343232677408900000000000000) (1039873657948180060307048523982806241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS003G021082Y ^ 2) = (q11EdgeS003G021082Y * q11EdgeS003G021082Y) := pow_two q11EdgeS003G021082Y
  have hBridge16 : (q11EdgeS003G021082Y ^ 2) = N3.frac (103528794343232677408900000000000000) (1039873657948180060307048523982806241) := hBridge15.trans hBridge14
  have hInt17 : (25996841448704501507676213099570156025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1039873657948180060307048523982806241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25996841448704501507676213099570156025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((3311505439886587657602242903077200542550241 : Int) * 1039873657948180060307048523982806241 + (103528794343232677408900000000000000 : Int) * 25996841448704501507676213099570156025000000) * (25996841448704501507676213099570156025000000 : Int) = (5899725298467404592824742903077200542550241 : Int) * 25996841448704501507676213099570156025000000 * 1039873657948180060307048523982806241 := rfl
  have hBridge21 : ((q11EdgeS003G021082E2U ^ 2) + (q11EdgeS003G021082Y ^ 2)) = N3.frac (5899725298467404592824742903077200542550241) (25996841448704501507676213099570156025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G021082E2LogArgument = N3.frac (5899725298467404592824742903077200542550241) (25996841448704501507676213099570156025000000) := rfl
  have hInt23 : (25996841448704501507676213099570156025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25996841448704501507676213099570156025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5899725298467404592824742903077200542550241 : Int) * 25996841448704501507676213099570156025000000 = (5899725298467404592824742903077200542550241 : Int) * 25996841448704501507676213099570156025000000 := rfl
  have hBridge26 : ((q11EdgeS003G021082E2U ^ 2) + (q11EdgeS003G021082Y ^ 2)) = q11EdgeS003G021082E2LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G021082E2AtanArgument_exact : q11EdgeS003G021082E2U / q11EdgeS003G021082Y = q11EdgeS003G021082E2AtanArgument := by
  have hBridge1 : q11EdgeS003G021082E2U = N3.frac (1819754225132225831921) (5098709782749406645000) := rfl
  have hBridge2 : q11EdgeS003G021082Y = N3.frac (321758907170000000) (1019741956549881329) := rfl
  have hInt3 : (5098709782749406645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1019741956549881329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1608794535850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (321758907170000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1819754225132225831921 : Int) * 1019741956549881329 * (1608794535850000000000 : Int) = (1819754225132225831921 : Int) * 5098709782749406645000 * (321758907170000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G021082E2U / q11EdgeS003G021082Y) = N3.frac (1819754225132225831921) (1608794535850000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G021082E2AtanArgument = N3.frac (1819754225132225831921) (1608794535850000000000) := rfl
  have hInt10 : (1608794535850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1608794535850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1819754225132225831921 : Int) * 1608794535850000000000 = (1819754225132225831921 : Int) * 1608794535850000000000 := rfl
  have hBridge13 : (q11EdgeS003G021082E2U / q11EdgeS003G021082Y) = q11EdgeS003G021082E2AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G021082E2LogK : Int := -2
def q11EdgeS003G021082E2LogDown : Rat := ((249523257629 : Rat) / 274877906944)
def q11EdgeS003G021082E2LogUp : Rat := ((998093030517 : Rat) / 1099511627776)
def q11EdgeS003G021082E2LogY : Rat := ((-25354649315 : Rat) / 524401164573)
theorem q11EdgeS003G021082E2LogK_exact : logRed q11EdgeS003G021082E2LogArgument = q11EdgeS003G021082E2LogK := by
  have hBridge1 : q11EdgeS003G021082E2LogArgument = N3.frac (5899725298467404592824742903077200542550241) (25996841448704501507676213099570156025000000) := rfl
  have hInt2 : (25996841448704501507676213099570156025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (844605282634218390944832151674002169043361 : Int) * 5899725298467404592824742903077200542550241 + (-191674791070613892311514299830548966092730 : Int) * 25996841448704501507676213099570156025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G021082E2LogArgument.num = (5899725298467404592824742903077200542550241 : Int) ∧ q11EdgeS003G021082E2LogArgument.den = (25996841448704501507676213099570156025000000 : Nat) := N3.canonical hInt2 (844605282634218390944832151674002169043361) (-191674791070613892311514299830548966092730) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 142 ≤ 5899725298467404592824742903077200542550241 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (5899725298467404592824742903077200542550241 : Nat) < 2 ^ (142 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 5899725298467404592824742903077200542550241 = 142 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25996841448704501507676213099570156025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25996841448704501507676213099570156025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25996841448704501507676213099570156025000000 = 144 := N3.log2 hInt8 hInt9
  have hInt11 : (-2 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hInt12 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge13 : ((2 : Rat) ^ 2) = 4 := by exact_mod_cast hInt12
  have hBridge14 : ((1 : Rat) / 4) = N3.frac (1) (4) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge15 : pow2z (-2 : Int) = ((1 : Rat) / 4) := by rw [root129_pow2z_neg _ hInt11]; change 1 / (2 : Rat) ^ 2 = ((1 : Rat) / 4); rw [hBridge13]
  have hBridge16 : pow2z (-2 : Int) = ((1 : Rat) / 4) := hBridge15
  have hBridge17 : pow2z (-2 : Int) = N3.frac (1) (4) := hBridge16.trans hBridge14
  have hInt18 : (25996841448704501507676213099570156025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (6499210362176125376919053274892539006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (5899725298467404592824742903077200542550241 : Int) * 4 * (6499210362176125376919053274892539006250000 : Int) = (5899725298467404592824742903077200542550241 : Int) * 25996841448704501507676213099570156025000000 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS003G021082E2LogArgument / pow2z (-2 : Int)) = N3.frac (5899725298467404592824742903077200542550241) (6499210362176125376919053274892539006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge17).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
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
  have hInt40 : 0 < (6499210362176125376919053274892539006250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6499210362176125376919053274892539006249999 rfl
  have hInt41 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt42 : (5899725298467404592824742903077200542550241 : Int) * 3 ≤ (4 : Int) * 6499210362176125376919053274892539006250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8297665553302287729201984390338554397349277 rfl
  have hBridge43 : (q11EdgeS003G021082E2LogArgument / pow2z (-2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge23, hBridge31] using N3.le hInt40 hInt41 hInt42
  have hInt44 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt45 : 0 < (6499210362176125376919053274892539006250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6499210362176125376919053274892539006249999 rfl
  have hInt46 : (2 : Int) * 6499210362176125376919053274892539006250000 ≤ (5899725298467404592824742903077200542550241 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4700755171049963024636122159446523615150723 rfl
  have hBridge47 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G021082E2LogArgument / pow2z (-2 : Int)) := by simpa only [hBridge39, hBridge23] using N3.le hInt44 hInt45 hInt46
  have hInt48 : (142 : Int) - 144 = -2 := rfl
  have he : (Nat.log2 q11EdgeS003G021082E2LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G021082E2LogArgument.den : Int) = -2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 5899725298467404592824742903077200542550241 : Int) - (Nat.log2 25996841448704501507676213099570156025000000 : Int)) = -2
    rw [hBridge7, hBridge10]
    exact hInt48
  exact root129_logRed_middle q11EdgeS003G021082E2LogArgument (-2) he hBridge43 hBridge47
theorem q11EdgeS003G021082E2LogDown_exact : rdn (q11EdgeS003G021082E2LogArgument / pow2z q11EdgeS003G021082E2LogK) = q11EdgeS003G021082E2LogDown := by
  have hInt1 : (-2 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hInt2 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge3 : ((2 : Rat) ^ 2) = 4 := by exact_mod_cast hInt2
  have hBridge4 : ((1 : Rat) / 4) = N3.frac (1) (4) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : pow2z (-2 : Int) = ((1 : Rat) / 4) := by rw [root129_pow2z_neg _ hInt1]; change 1 / (2 : Rat) ^ 2 = ((1 : Rat) / 4); rw [hBridge3]
  have hBridge6 : pow2z (-2 : Int) = ((1 : Rat) / 4) := hBridge5
  have hBridge7 : pow2z (-2 : Int) = N3.frac (1) (4) := hBridge6.trans hBridge4
  have hBridge8 : pow2z q11EdgeS003G021082E2LogK = pow2z (-2 : Int) := by simp only [q11EdgeS003G021082E2LogK]
  have hBridge9 : pow2z q11EdgeS003G021082E2LogK = N3.frac (1) (4) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS003G021082E2LogArgument = N3.frac (5899725298467404592824742903077200542550241) (25996841448704501507676213099570156025000000) := rfl
  have hInt11 : (25996841448704501507676213099570156025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6499210362176125376919053274892539006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5899725298467404592824742903077200542550241 : Int) * 4 * (6499210362176125376919053274892539006250000 : Int) = (5899725298467404592824742903077200542550241 : Int) * 25996841448704501507676213099570156025000000 * (1 : Int) := rfl
  have hBridge16 : (q11EdgeS003G021082E2LogArgument / pow2z q11EdgeS003G021082E2LogK) = N3.frac (5899725298467404592824742903077200542550241) (6499210362176125376919053274892539006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge9).trans (N3.div hInt11 hInt14 hInt12 hInt13 hInt15)
  have hInt17 : 0 < (6499210362176125376919053274892539006250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt18 : (998093030516 : Int) * 6499210362176125376919053274892539006250000 ≤ (5899725298467404592824742903077200542550241 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3784543942800916891967896946804267446094016 rfl
  have hInt19 : (5899725298467404592824742903077200542550241 : Int) * 1099511627776 < ((998093030516 : Int)+1) * 6499210362176125376919053274892539006250000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2714666419375208484951156328088271560155983 rfl
  have hBridge20 : (rdn (q11EdgeS003G021082E2LogArgument / pow2z q11EdgeS003G021082E2LogK)) = N3.frac (998093030516) 1099511627776 := root129_rdn_cert (998093030516 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS003G021082E2LogDown = N3.frac (249523257629) (274877906944) := rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (998093030516 : Int) * 274877906944 = (249523257629 : Int) * 1099511627776 := rfl
  have hBridge25 : (rdn (q11EdgeS003G021082E2LogArgument / pow2z q11EdgeS003G021082E2LogK)) = q11EdgeS003G021082E2LogDown := by simpa only [hBridge20, hBridge21] using N3.eq hInt22 hInt23 hInt24
  exact hBridge25
theorem q11EdgeS003G021082E2LogUp_exact : rup (q11EdgeS003G021082E2LogArgument / pow2z q11EdgeS003G021082E2LogK) = q11EdgeS003G021082E2LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge2 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge8 : ((1 : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hInt9 : (-2 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hInt10 : (-(-2 : Int)).toNat = 2 := by decide +kernel
  have hInt11 : (2 : Nat) ^ 2 = 4 := rfl
  have hBridge12 : (2 : Rat) ^ 2 = 4 := by exact_mod_cast hInt11
  have hBridge13 : pow2z (-2 : Int) = ((1 : Rat) / (4 : Rat)) := by rw [root129_pow2z_neg _ hInt9, hInt10, hBridge12]
  have hBridge14 : pow2z (-2 : Int) = N3.frac (1) (4) := hBridge13.trans hBridge8
  have hBridge15 : pow2z q11EdgeS003G021082E2LogK = pow2z (-2 : Int) := by simp only [q11EdgeS003G021082E2LogK]
  have hBridge16 : pow2z q11EdgeS003G021082E2LogK = N3.frac (1) (4) := hBridge15.trans hBridge14
  have hBridge17 : q11EdgeS003G021082E2LogArgument = N3.frac (5899725298467404592824742903077200542550241) (25996841448704501507676213099570156025000000) := rfl
  have hInt18 : (25996841448704501507676213099570156025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (6499210362176125376919053274892539006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (5899725298467404592824742903077200542550241 : Int) * 4 * (6499210362176125376919053274892539006250000 : Int) = (5899725298467404592824742903077200542550241 : Int) * 25996841448704501507676213099570156025000000 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS003G021082E2LogArgument / pow2z q11EdgeS003G021082E2LogK) = N3.frac (5899725298467404592824742903077200542550241) (6499210362176125376919053274892539006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge17 hBridge16).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hInt24 : 0 < (6499210362176125376919053274892539006250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt25 : ((998093030517 : Int)-1) * 6499210362176125376919053274892539006250000 < (5899725298467404592824742903077200542550241 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3784543942800916891967896946804267446094015 rfl
  have hInt26 : (5899725298467404592824742903077200542550241 : Int) * 1099511627776 ≤ (998093030517 : Int) * 6499210362176125376919053274892539006250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2714666419375208484951156328088271560155984 rfl
  have hBridge27 : (rup (q11EdgeS003G021082E2LogArgument / pow2z q11EdgeS003G021082E2LogK)) = N3.frac (998093030517) 1099511627776 := root129_rup_cert (998093030517 : Int) hInt24 hBridge23 hInt25 hInt26
  have hBridge28 : q11EdgeS003G021082E2LogUp = N3.frac (998093030517) (1099511627776) := rfl
  have hInt29 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (998093030517 : Int) * 1099511627776 = (998093030517 : Int) * 1099511627776 := rfl
  have hBridge32 : (rup (q11EdgeS003G021082E2LogArgument / pow2z q11EdgeS003G021082E2LogK)) = q11EdgeS003G021082E2LogUp := by simpa only [hBridge27, hBridge28] using N3.eq hInt29 hInt30 hInt31
  exact hBridge32
theorem q11EdgeS003G021082E2LogY_exact : logCoordinate q11EdgeS003G021082E2LogDown = q11EdgeS003G021082E2LogY := by
  have hBridge1 : q11EdgeS003G021082E2LogDown = N3.frac (249523257629) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((249523257629 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-25354649315 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS003G021082E2LogDown - (1 : Rat)) = N3.frac (-25354649315) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((249523257629 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (524401164573 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS003G021082E2LogDown + (1 : Rat)) = N3.frac (524401164573) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (524401164573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (524401164573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-25354649315 : Int) * 274877906944 * (524401164573 : Int) = (-25354649315 : Int) * 274877906944 * (524401164573 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G021082E2LogDown - (1 : Rat)) / (q11EdgeS003G021082E2LogDown + (1 : Rat))) = N3.frac (-25354649315) (524401164573) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G021082E2LogDown = ((q11EdgeS003G021082E2LogDown - (1 : Rat)) / (q11EdgeS003G021082E2LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G021082E2LogDown = N3.frac (-25354649315) (524401164573) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G021082E2LogY = N3.frac (-25354649315) (524401164573) := rfl
  have hInt23 : (524401164573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (524401164573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-25354649315 : Int) * 524401164573 = (-25354649315 : Int) * 524401164573 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G021082E2LogDown = q11EdgeS003G021082E2LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G021082E2LogH0 : Rat := ((13465529943042188915587964286738279611741502442105446298301607565227100314698824227497952914679050474591414520804530972 : Rat) / 13455030624869701503702834559789349245684198239237904483307373694215410119066664954531828833480026239726712727438925997)
def q11EdgeS003G021082E2LogH1 : Rat := ((16332244791129237757715303711583808289689674597554018010954125362706276248757329522939135316471 : Rat) / 48927992326670014393439264754174741047464328066776045252296756040719544904004197837730397338693)
def q11EdgeS003G021082E2LogH2 : Rat := ((178219816435108025342400471628897293848652474344855512979676339181021792 : Rat) / 889610919463017870870351399109095485429930099295195044435424766936989585)
def q11EdgeS003G021082E2LogH3 : Rat := ((92596632698049653013047349030031728160308413039 : Rat) / 646997802602621853954789229226975298450904165173)
def q11EdgeS003G021082E2LogH4 : Rat := ((37416643452317093860724 : Rat) / 336106932828967214777291)
def q11EdgeS003G021082E2LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G021082E2LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G021082E2LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G021082E2LogP1 : Rat := ((642858241886629969225 : Rat) / 274996581405518630272329)
def q11EdgeS003G021082E2LogP2 : Rat := ((413266719161568846653847968777924447100625 : Rat) / 75623119784722034877832507312243866052703084241)
def q11EdgeS003G021082E2LogP3 : Rat := ((265671916510461802052229945401419398479405250892827284228265625 : Rat) / 20796099416018599578787435303848985373686677645861702337451488058267289)
def q11EdgeS003G021082E2LogP4 : Rat := ((170789381166567015324604249772389191743632445860239716851200740956813103968875390625 : Rat) / 5718856245974417266765628347890554148404921462350446847671049407356829923844646500513942546081)
def q11EdgeS003G021082E2LogP5 : Rat := ((109793361309644783247865239425956735532720919426620895776076785872296355842017751791376103572703603515625 : Rat) / 1572665917192562513419811831663690171573477716274560264282680042181021961968830968711512461056106963084940448661692649)
def q11EdgeS003G021082E2LogP6 : Rat := ((70581567222341786252628574689150949525850445298058050404191641914482979096500638567666489144873537501482712050730195556640625 : Rat) / 432477750920929138435118804565354404577163957681274838529815424336401888272768756187211869143800231332290161781185681670666752947140967409521)
theorem q11EdgeS003G021082E2LogH6_exact : hsum (q11EdgeS003G021082E2LogY ^ 2) 6 0 = q11EdgeS003G021082E2LogH6 := by
  have hBridge1 : q11EdgeS003G021082E2LogY = N3.frac (-25354649315) (524401164573) := rfl
  have hInt2 : (524401164573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (524401164573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (274996581405518630272329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-25354649315 : Int) * (-25354649315 : Int) * (274996581405518630272329 : Int) = (642858241886629969225 : Int) * 524401164573 * 524401164573 := rfl
  have hBridge6 : (q11EdgeS003G021082E2LogY * q11EdgeS003G021082E2LogY) = N3.frac (642858241886629969225) (274996581405518630272329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G021082E2LogY ^ 2) = (q11EdgeS003G021082E2LogY * q11EdgeS003G021082E2LogY) := pow_two q11EdgeS003G021082E2LogY
  have hBridge8 : (q11EdgeS003G021082E2LogY ^ 2) = N3.frac (642858241886629969225) (274996581405518630272329) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G021082E2LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G021082E2LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G021082E2LogH5_exact : hsum (q11EdgeS003G021082E2LogY ^ 2) 5 1 = q11EdgeS003G021082E2LogH5 := by
  have hBridge1 : q11EdgeS003G021082E2LogY = N3.frac (-25354649315) (524401164573) := rfl
  have hInt2 : (524401164573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (524401164573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (274996581405518630272329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-25354649315 : Int) * (-25354649315 : Int) * (274996581405518630272329 : Int) = (642858241886629969225 : Int) * 524401164573 * 524401164573 := rfl
  have hBridge6 : (q11EdgeS003G021082E2LogY * q11EdgeS003G021082E2LogY) = N3.frac (642858241886629969225) (274996581405518630272329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G021082E2LogY ^ 2) = (q11EdgeS003G021082E2LogY * q11EdgeS003G021082E2LogY) := pow_two q11EdgeS003G021082E2LogY
  have hBridge8 : (q11EdgeS003G021082E2LogY ^ 2) = N3.frac (642858241886629969225) (274996581405518630272329) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G021082E2LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G021082E2LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (274996581405518630272329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (642858241886629969225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 274996581405518630272329 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G021082E2LogY ^ 2) * q11EdgeS003G021082E2LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G021082E2LogY ^ 2) * q11EdgeS003G021082E2LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G021082E2LogY ^ 2) * q11EdgeS003G021082E2LogH6)) = q11EdgeS003G021082E2LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G021082E2LogY ^ 2) 5 0 q11EdgeS003G021082E2LogH6 q11EdgeS003G021082E2LogH5 q11EdgeS003G021082E2LogH6_exact hBridge32
theorem q11EdgeS003G021082E2LogH4_exact : hsum (q11EdgeS003G021082E2LogY ^ 2) 4 2 = q11EdgeS003G021082E2LogH4 := by
  have hBridge1 : q11EdgeS003G021082E2LogY = N3.frac (-25354649315) (524401164573) := rfl
  have hInt2 : (524401164573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (524401164573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (274996581405518630272329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-25354649315 : Int) * (-25354649315 : Int) * (274996581405518630272329 : Int) = (642858241886629969225 : Int) * 524401164573 * 524401164573 := rfl
  have hBridge6 : (q11EdgeS003G021082E2LogY * q11EdgeS003G021082E2LogY) = N3.frac (642858241886629969225) (274996581405518630272329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G021082E2LogY ^ 2) = (q11EdgeS003G021082E2LogY * q11EdgeS003G021082E2LogY) := pow_two q11EdgeS003G021082E2LogY
  have hBridge8 : (q11EdgeS003G021082E2LogY ^ 2) = N3.frac (642858241886629969225) (274996581405518630272329) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G021082E2LogH4 = N3.frac (37416643452317093860724) (336106932828967214777291) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G021082E2LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (274996581405518630272329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3024962395460704932995619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (642858241886629969225 : Int) * (1 : Int) * (3024962395460704932995619 : Int) = (642858241886629969225 : Int) * 274996581405518630272329 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G021082E2LogY ^ 2) * q11EdgeS003G021082E2LogH5) = N3.frac (642858241886629969225) (3024962395460704932995619) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3024962395460704932995619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (336106932828967214777291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3024962395460704932995619 + (642858241886629969225 : Int) * 9) * (336106932828967214777291 : Int) = (37416643452317093860724 : Int) * 9 * 3024962395460704932995619 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G021082E2LogY ^ 2) * q11EdgeS003G021082E2LogH5)) = N3.frac (37416643452317093860724) (336106932828967214777291) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (336106932828967214777291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (336106932828967214777291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (37416643452317093860724 : Int) * 336106932828967214777291 = (37416643452317093860724 : Int) * 336106932828967214777291 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G021082E2LogY ^ 2) * q11EdgeS003G021082E2LogH5)) = q11EdgeS003G021082E2LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G021082E2LogY ^ 2) 4 1 q11EdgeS003G021082E2LogH5 q11EdgeS003G021082E2LogH4 q11EdgeS003G021082E2LogH5_exact hBridge32
theorem q11EdgeS003G021082E2LogH3_exact : hsum (q11EdgeS003G021082E2LogY ^ 2) 3 3 = q11EdgeS003G021082E2LogH3 := by
  have hBridge1 : q11EdgeS003G021082E2LogY = N3.frac (-25354649315) (524401164573) := rfl
  have hInt2 : (524401164573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (524401164573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (274996581405518630272329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-25354649315 : Int) * (-25354649315 : Int) * (274996581405518630272329 : Int) = (642858241886629969225 : Int) * 524401164573 * 524401164573 := rfl
  have hBridge6 : (q11EdgeS003G021082E2LogY * q11EdgeS003G021082E2LogY) = N3.frac (642858241886629969225) (274996581405518630272329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G021082E2LogY ^ 2) = (q11EdgeS003G021082E2LogY * q11EdgeS003G021082E2LogY) := pow_two q11EdgeS003G021082E2LogY
  have hBridge8 : (q11EdgeS003G021082E2LogY ^ 2) = N3.frac (642858241886629969225) (274996581405518630272329) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G021082E2LogH3 = N3.frac (92596632698049653013047349030031728160308413039) (646997802602621853954789229226975298450904165173) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G021082E2LogH4 = N3.frac (37416643452317093860724) (336106932828967214777291) := rfl
  have hInt19 : (274996581405518630272329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (336106932828967214777291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (92428257514660264850684175603853614064414880739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (642858241886629969225 : Int) * (37416643452317093860724 : Int) * (92428257514660264850684175603853614064414880739 : Int) = (24053597627055451766167632311159156556218900 : Int) * 274996581405518630272329 * 336106932828967214777291 := rfl
  have hBridge23 : ((q11EdgeS003G021082E2LogY ^ 2) * q11EdgeS003G021082E2LogH4) = N3.frac (24053597627055451766167632311159156556218900) (92428257514660264850684175603853614064414880739) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (92428257514660264850684175603853614064414880739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (646997802602621853954789229226975298450904165173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 92428257514660264850684175603853614064414880739 + (24053597627055451766167632311159156556218900 : Int) * 7) * (646997802602621853954789229226975298450904165173 : Int) = (92596632698049653013047349030031728160308413039 : Int) * 7 * 92428257514660264850684175603853614064414880739 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G021082E2LogY ^ 2) * q11EdgeS003G021082E2LogH4)) = N3.frac (92596632698049653013047349030031728160308413039) (646997802602621853954789229226975298450904165173) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (646997802602621853954789229226975298450904165173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (646997802602621853954789229226975298450904165173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (92596632698049653013047349030031728160308413039 : Int) * 646997802602621853954789229226975298450904165173 = (92596632698049653013047349030031728160308413039 : Int) * 646997802602621853954789229226975298450904165173 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G021082E2LogY ^ 2) * q11EdgeS003G021082E2LogH4)) = q11EdgeS003G021082E2LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G021082E2LogY ^ 2) 3 2 q11EdgeS003G021082E2LogH4 q11EdgeS003G021082E2LogH3 q11EdgeS003G021082E2LogH4_exact hBridge32
theorem q11EdgeS003G021082E2LogH2_exact : hsum (q11EdgeS003G021082E2LogY ^ 2) 2 4 = q11EdgeS003G021082E2LogH2 := by
  have hBridge1 : q11EdgeS003G021082E2LogY = N3.frac (-25354649315) (524401164573) := rfl
  have hInt2 : (524401164573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (524401164573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (274996581405518630272329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-25354649315 : Int) * (-25354649315 : Int) * (274996581405518630272329 : Int) = (642858241886629969225 : Int) * 524401164573 * 524401164573 := rfl
  have hBridge6 : (q11EdgeS003G021082E2LogY * q11EdgeS003G021082E2LogY) = N3.frac (642858241886629969225) (274996581405518630272329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G021082E2LogY ^ 2) = (q11EdgeS003G021082E2LogY * q11EdgeS003G021082E2LogY) := pow_two q11EdgeS003G021082E2LogY
  have hBridge8 : (q11EdgeS003G021082E2LogY ^ 2) = N3.frac (642858241886629969225) (274996581405518630272329) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G021082E2LogH2 = N3.frac (178219816435108025342400471628897293848652474344855512979676339181021792) (889610919463017870870351399109095485429930099295195044435424766936989585) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G021082E2LogH3 = N3.frac (92596632698049653013047349030031728160308413039) (646997802602621853954789229226975298450904165173) := rfl
  have hInt19 : (274996581405518630272329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (646997802602621853954789229226975298450904165173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (177922183892603574174070279821819097085986019859039008887084953387397917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (642858241886629969225 : Int) * (92596632698049653013047349030031728160308413039 : Int) * (177922183892603574174070279821819097085986019859039008887084953387397917 : Int) = (59526508500890233666038361415639352533290897163300818518277158724775 : Int) * 274996581405518630272329 * 646997802602621853954789229226975298450904165173 := rfl
  have hBridge23 : ((q11EdgeS003G021082E2LogY ^ 2) * q11EdgeS003G021082E2LogH3) = N3.frac (59526508500890233666038361415639352533290897163300818518277158724775) (177922183892603574174070279821819097085986019859039008887084953387397917) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (177922183892603574174070279821819097085986019859039008887084953387397917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (889610919463017870870351399109095485429930099295195044435424766936989585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 177922183892603574174070279821819097085986019859039008887084953387397917 + (59526508500890233666038361415639352533290897163300818518277158724775 : Int) * 5) * (889610919463017870870351399109095485429930099295195044435424766936989585 : Int) = (178219816435108025342400471628897293848652474344855512979676339181021792 : Int) * 5 * 177922183892603574174070279821819097085986019859039008887084953387397917 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G021082E2LogY ^ 2) * q11EdgeS003G021082E2LogH3)) = N3.frac (178219816435108025342400471628897293848652474344855512979676339181021792) (889610919463017870870351399109095485429930099295195044435424766936989585) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (889610919463017870870351399109095485429930099295195044435424766936989585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (889610919463017870870351399109095485429930099295195044435424766936989585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (178219816435108025342400471628897293848652474344855512979676339181021792 : Int) * 889610919463017870870351399109095485429930099295195044435424766936989585 = (178219816435108025342400471628897293848652474344855512979676339181021792 : Int) * 889610919463017870870351399109095485429930099295195044435424766936989585 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G021082E2LogY ^ 2) * q11EdgeS003G021082E2LogH3)) = q11EdgeS003G021082E2LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G021082E2LogY ^ 2) 2 3 q11EdgeS003G021082E2LogH3 q11EdgeS003G021082E2LogH2 q11EdgeS003G021082E2LogH3_exact hBridge32
theorem q11EdgeS003G021082E2LogH1_exact : hsum (q11EdgeS003G021082E2LogY ^ 2) 1 5 = q11EdgeS003G021082E2LogH1 := by
  have hBridge1 : q11EdgeS003G021082E2LogY = N3.frac (-25354649315) (524401164573) := rfl
  have hInt2 : (524401164573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (524401164573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (274996581405518630272329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-25354649315 : Int) * (-25354649315 : Int) * (274996581405518630272329 : Int) = (642858241886629969225 : Int) * 524401164573 * 524401164573 := rfl
  have hBridge6 : (q11EdgeS003G021082E2LogY * q11EdgeS003G021082E2LogY) = N3.frac (642858241886629969225) (274996581405518630272329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G021082E2LogY ^ 2) = (q11EdgeS003G021082E2LogY * q11EdgeS003G021082E2LogY) := pow_two q11EdgeS003G021082E2LogY
  have hBridge8 : (q11EdgeS003G021082E2LogY ^ 2) = N3.frac (642858241886629969225) (274996581405518630272329) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G021082E2LogH1 = N3.frac (16332244791129237757715303711583808289689674597554018010954125362706276248757329522939135316471) (48927992326670014393439264754174741047464328066776045252296756040719544904004197837730397338693) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G021082E2LogH2 = N3.frac (178219816435108025342400471628897293848652474344855512979676339181021792) (889610919463017870870351399109095485429930099295195044435424766936989585) := rfl
  have hInt19 : (274996581405518630272329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (889610919463017870870351399109095485429930099295195044435424766936989585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (48927992326670014393439264754174741047464328066776045252296756040719544904004197837730397338693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (642858241886629969225 : Int) * (178219816435108025342400471628897293848652474344855512979676339181021792 : Int) * (48927992326670014393439264754174741047464328066776045252296756040719544904004197837730397338693 : Int) = (22914015572566293235548793525561273868231908628669593521873349133094614089263577029002870240 : Int) * 274996581405518630272329 * 889610919463017870870351399109095485429930099295195044435424766936989585 := rfl
  have hBridge23 : ((q11EdgeS003G021082E2LogY ^ 2) * q11EdgeS003G021082E2LogH2) = N3.frac (22914015572566293235548793525561273868231908628669593521873349133094614089263577029002870240) (48927992326670014393439264754174741047464328066776045252296756040719544904004197837730397338693) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (48927992326670014393439264754174741047464328066776045252296756040719544904004197837730397338693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (48927992326670014393439264754174741047464328066776045252296756040719544904004197837730397338693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 48927992326670014393439264754174741047464328066776045252296756040719544904004197837730397338693 + (22914015572566293235548793525561273868231908628669593521873349133094614089263577029002870240 : Int) * 3) * (48927992326670014393439264754174741047464328066776045252296756040719544904004197837730397338693 : Int) = (16332244791129237757715303711583808289689674597554018010954125362706276248757329522939135316471 : Int) * 3 * 48927992326670014393439264754174741047464328066776045252296756040719544904004197837730397338693 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G021082E2LogY ^ 2) * q11EdgeS003G021082E2LogH2)) = N3.frac (16332244791129237757715303711583808289689674597554018010954125362706276248757329522939135316471) (48927992326670014393439264754174741047464328066776045252296756040719544904004197837730397338693) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (48927992326670014393439264754174741047464328066776045252296756040719544904004197837730397338693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (48927992326670014393439264754174741047464328066776045252296756040719544904004197837730397338693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (16332244791129237757715303711583808289689674597554018010954125362706276248757329522939135316471 : Int) * 48927992326670014393439264754174741047464328066776045252296756040719544904004197837730397338693 = (16332244791129237757715303711583808289689674597554018010954125362706276248757329522939135316471 : Int) * 48927992326670014393439264754174741047464328066776045252296756040719544904004197837730397338693 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G021082E2LogY ^ 2) * q11EdgeS003G021082E2LogH2)) = q11EdgeS003G021082E2LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G021082E2LogY ^ 2) 1 4 q11EdgeS003G021082E2LogH2 q11EdgeS003G021082E2LogH1 q11EdgeS003G021082E2LogH2_exact hBridge32
theorem q11EdgeS003G021082E2LogH0_exact : hsum (q11EdgeS003G021082E2LogY ^ 2) 0 6 = q11EdgeS003G021082E2LogH0 := by
  have hBridge1 : q11EdgeS003G021082E2LogY = N3.frac (-25354649315) (524401164573) := rfl
  have hInt2 : (524401164573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (524401164573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (274996581405518630272329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-25354649315 : Int) * (-25354649315 : Int) * (274996581405518630272329 : Int) = (642858241886629969225 : Int) * 524401164573 * 524401164573 := rfl
  have hBridge6 : (q11EdgeS003G021082E2LogY * q11EdgeS003G021082E2LogY) = N3.frac (642858241886629969225) (274996581405518630272329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G021082E2LogY ^ 2) = (q11EdgeS003G021082E2LogY * q11EdgeS003G021082E2LogY) := pow_two q11EdgeS003G021082E2LogY
  have hBridge8 : (q11EdgeS003G021082E2LogY ^ 2) = N3.frac (642858241886629969225) (274996581405518630272329) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G021082E2LogH0 = N3.frac (13465529943042188915587964286738279611741502442105446298301607565227100314698824227497952914679050474591414520804530972) (13455030624869701503702834559789349245684198239237904483307373694215410119066664954531828833480026239726712727438925997) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G021082E2LogH1 = N3.frac (16332244791129237757715303711583808289689674597554018010954125362706276248757329522939135316471) (48927992326670014393439264754174741047464328066776045252296756040719544904004197837730397338693) := rfl
  have hInt19 : (274996581405518630272329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (48927992326670014393439264754174741047464328066776045252296756040719544904004197837730397338693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (13455030624869701503702834559789349245684198239237904483307373694215410119066664954531828833480026239726712727438925997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (642858241886629969225 : Int) * (16332244791129237757715303711583808289689674597554018010954125362706276248757329522939135316471 : Int) * (13455030624869701503702834559789349245684198239237904483307373694215410119066664954531828833480026239726712727438925997 : Int) = (10499318172487411885129726948930366057304202867541814994233871011690195632159272966124081199024234864701793365604975 : Int) * 274996581405518630272329 * 48927992326670014393439264754174741047464328066776045252296756040719544904004197837730397338693 := rfl
  have hBridge23 : ((q11EdgeS003G021082E2LogY ^ 2) * q11EdgeS003G021082E2LogH1) = N3.frac (10499318172487411885129726948930366057304202867541814994233871011690195632159272966124081199024234864701793365604975) (13455030624869701503702834559789349245684198239237904483307373694215410119066664954531828833480026239726712727438925997) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (13455030624869701503702834559789349245684198239237904483307373694215410119066664954531828833480026239726712727438925997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (13455030624869701503702834559789349245684198239237904483307373694215410119066664954531828833480026239726712727438925997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 13455030624869701503702834559789349245684198239237904483307373694215410119066664954531828833480026239726712727438925997 + (10499318172487411885129726948930366057304202867541814994233871011690195632159272966124081199024234864701793365604975 : Int) * 1) * (13455030624869701503702834559789349245684198239237904483307373694215410119066664954531828833480026239726712727438925997 : Int) = (13465529943042188915587964286738279611741502442105446298301607565227100314698824227497952914679050474591414520804530972 : Int) * 1 * 13455030624869701503702834559789349245684198239237904483307373694215410119066664954531828833480026239726712727438925997 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G021082E2LogY ^ 2) * q11EdgeS003G021082E2LogH1)) = N3.frac (13465529943042188915587964286738279611741502442105446298301607565227100314698824227497952914679050474591414520804530972) (13455030624869701503702834559789349245684198239237904483307373694215410119066664954531828833480026239726712727438925997) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (13455030624869701503702834559789349245684198239237904483307373694215410119066664954531828833480026239726712727438925997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (13455030624869701503702834559789349245684198239237904483307373694215410119066664954531828833480026239726712727438925997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (13465529943042188915587964286738279611741502442105446298301607565227100314698824227497952914679050474591414520804530972 : Int) * 13455030624869701503702834559789349245684198239237904483307373694215410119066664954531828833480026239726712727438925997 = (13465529943042188915587964286738279611741502442105446298301607565227100314698824227497952914679050474591414520804530972 : Int) * 13455030624869701503702834559789349245684198239237904483307373694215410119066664954531828833480026239726712727438925997 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G021082E2LogY ^ 2) * q11EdgeS003G021082E2LogH1)) = q11EdgeS003G021082E2LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G021082E2LogY ^ 2) 0 5 q11EdgeS003G021082E2LogH1 q11EdgeS003G021082E2LogH0 q11EdgeS003G021082E2LogH1_exact hBridge32
theorem q11EdgeS003G021082E2LogP0_exact : (q11EdgeS003G021082E2LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G021082E2LogP0 := by
  have hBridge1 : q11EdgeS003G021082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G021082E2LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G021082E2LogP1_exact : (q11EdgeS003G021082E2LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G021082E2LogP1 := by
  have hBridge1 : q11EdgeS003G021082E2LogP1 = N3.frac (642858241886629969225) (274996581405518630272329) := rfl
  have hBridge2 : q11EdgeS003G021082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G021082E2LogY = N3.frac (-25354649315) (524401164573) := rfl
  have hInt4 : (524401164573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (524401164573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (274996581405518630272329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-25354649315 : Int) * (-25354649315 : Int) * (274996581405518630272329 : Int) = (642858241886629969225 : Int) * 524401164573 * 524401164573 := rfl
  have hBridge8 : (q11EdgeS003G021082E2LogY * q11EdgeS003G021082E2LogY) = N3.frac (642858241886629969225) (274996581405518630272329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G021082E2LogY ^ 2) = (q11EdgeS003G021082E2LogY * q11EdgeS003G021082E2LogY) := pow_two q11EdgeS003G021082E2LogY
  have hBridge10 : (q11EdgeS003G021082E2LogY ^ 2) = N3.frac (642858241886629969225) (274996581405518630272329) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (274996581405518630272329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (274996581405518630272329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (642858241886629969225 : Int) * (274996581405518630272329 : Int) = (642858241886629969225 : Int) * 1 * 274996581405518630272329 := rfl
  have hBridge15 : (q11EdgeS003G021082E2LogP0 * (q11EdgeS003G021082E2LogY ^ 2)) = N3.frac (642858241886629969225) (274996581405518630272329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (274996581405518630272329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (274996581405518630272329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (642858241886629969225 : Int) * 274996581405518630272329 = (642858241886629969225 : Int) * 274996581405518630272329 := rfl
  have hBridge19 : (q11EdgeS003G021082E2LogP0 * (q11EdgeS003G021082E2LogY ^ 2)) = q11EdgeS003G021082E2LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G021082E2LogY ^ 2) 0 q11EdgeS003G021082E2LogP0 q11EdgeS003G021082E2LogP1 q11EdgeS003G021082E2LogP0_exact hBridge19
theorem q11EdgeS003G021082E2LogP2_exact : (q11EdgeS003G021082E2LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G021082E2LogP2 := by
  have hBridge1 : q11EdgeS003G021082E2LogP2 = N3.frac (413266719161568846653847968777924447100625) (75623119784722034877832507312243866052703084241) := rfl
  have hBridge2 : q11EdgeS003G021082E2LogP1 = N3.frac (642858241886629969225) (274996581405518630272329) := rfl
  have hBridge3 : q11EdgeS003G021082E2LogY = N3.frac (-25354649315) (524401164573) := rfl
  have hInt4 : (524401164573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (524401164573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (274996581405518630272329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-25354649315 : Int) * (-25354649315 : Int) * (274996581405518630272329 : Int) = (642858241886629969225 : Int) * 524401164573 * 524401164573 := rfl
  have hBridge8 : (q11EdgeS003G021082E2LogY * q11EdgeS003G021082E2LogY) = N3.frac (642858241886629969225) (274996581405518630272329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G021082E2LogY ^ 2) = (q11EdgeS003G021082E2LogY * q11EdgeS003G021082E2LogY) := pow_two q11EdgeS003G021082E2LogY
  have hBridge10 : (q11EdgeS003G021082E2LogY ^ 2) = N3.frac (642858241886629969225) (274996581405518630272329) := hBridge9.trans hBridge8
  have hInt11 : (274996581405518630272329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (274996581405518630272329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (75623119784722034877832507312243866052703084241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (642858241886629969225 : Int) * (642858241886629969225 : Int) * (75623119784722034877832507312243866052703084241 : Int) = (413266719161568846653847968777924447100625 : Int) * 274996581405518630272329 * 274996581405518630272329 := rfl
  have hBridge15 : (q11EdgeS003G021082E2LogP1 * (q11EdgeS003G021082E2LogY ^ 2)) = N3.frac (413266719161568846653847968777924447100625) (75623119784722034877832507312243866052703084241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (75623119784722034877832507312243866052703084241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (75623119784722034877832507312243866052703084241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (413266719161568846653847968777924447100625 : Int) * 75623119784722034877832507312243866052703084241 = (413266719161568846653847968777924447100625 : Int) * 75623119784722034877832507312243866052703084241 := rfl
  have hBridge19 : (q11EdgeS003G021082E2LogP1 * (q11EdgeS003G021082E2LogY ^ 2)) = q11EdgeS003G021082E2LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G021082E2LogY ^ 2) 1 q11EdgeS003G021082E2LogP1 q11EdgeS003G021082E2LogP2 q11EdgeS003G021082E2LogP1_exact hBridge19
theorem q11EdgeS003G021082E2LogP3_exact : (q11EdgeS003G021082E2LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G021082E2LogP3 := by
  have hBridge1 : q11EdgeS003G021082E2LogP3 = N3.frac (265671916510461802052229945401419398479405250892827284228265625) (20796099416018599578787435303848985373686677645861702337451488058267289) := rfl
  have hBridge2 : q11EdgeS003G021082E2LogP2 = N3.frac (413266719161568846653847968777924447100625) (75623119784722034877832507312243866052703084241) := rfl
  have hBridge3 : q11EdgeS003G021082E2LogY = N3.frac (-25354649315) (524401164573) := rfl
  have hInt4 : (524401164573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (524401164573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (274996581405518630272329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-25354649315 : Int) * (-25354649315 : Int) * (274996581405518630272329 : Int) = (642858241886629969225 : Int) * 524401164573 * 524401164573 := rfl
  have hBridge8 : (q11EdgeS003G021082E2LogY * q11EdgeS003G021082E2LogY) = N3.frac (642858241886629969225) (274996581405518630272329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G021082E2LogY ^ 2) = (q11EdgeS003G021082E2LogY * q11EdgeS003G021082E2LogY) := pow_two q11EdgeS003G021082E2LogY
  have hBridge10 : (q11EdgeS003G021082E2LogY ^ 2) = N3.frac (642858241886629969225) (274996581405518630272329) := hBridge9.trans hBridge8
  have hInt11 : (75623119784722034877832507312243866052703084241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (274996581405518630272329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (20796099416018599578787435303848985373686677645861702337451488058267289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (413266719161568846653847968777924447100625 : Int) * (642858241886629969225 : Int) * (20796099416018599578787435303848985373686677645861702337451488058267289 : Int) = (265671916510461802052229945401419398479405250892827284228265625 : Int) * 75623119784722034877832507312243866052703084241 * 274996581405518630272329 := rfl
  have hBridge15 : (q11EdgeS003G021082E2LogP2 * (q11EdgeS003G021082E2LogY ^ 2)) = N3.frac (265671916510461802052229945401419398479405250892827284228265625) (20796099416018599578787435303848985373686677645861702337451488058267289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (20796099416018599578787435303848985373686677645861702337451488058267289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (20796099416018599578787435303848985373686677645861702337451488058267289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (265671916510461802052229945401419398479405250892827284228265625 : Int) * 20796099416018599578787435303848985373686677645861702337451488058267289 = (265671916510461802052229945401419398479405250892827284228265625 : Int) * 20796099416018599578787435303848985373686677645861702337451488058267289 := rfl
  have hBridge19 : (q11EdgeS003G021082E2LogP2 * (q11EdgeS003G021082E2LogY ^ 2)) = q11EdgeS003G021082E2LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G021082E2LogY ^ 2) 2 q11EdgeS003G021082E2LogP2 q11EdgeS003G021082E2LogP3 q11EdgeS003G021082E2LogP2_exact hBridge19
theorem q11EdgeS003G021082E2LogP4_exact : (q11EdgeS003G021082E2LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G021082E2LogP4 := by
  have hBridge1 : q11EdgeS003G021082E2LogP4 = N3.frac (170789381166567015324604249772389191743632445860239716851200740956813103968875390625) (5718856245974417266765628347890554148404921462350446847671049407356829923844646500513942546081) := rfl
  have hBridge2 : q11EdgeS003G021082E2LogP3 = N3.frac (265671916510461802052229945401419398479405250892827284228265625) (20796099416018599578787435303848985373686677645861702337451488058267289) := rfl
  have hBridge3 : q11EdgeS003G021082E2LogY = N3.frac (-25354649315) (524401164573) := rfl
  have hInt4 : (524401164573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (524401164573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (274996581405518630272329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-25354649315 : Int) * (-25354649315 : Int) * (274996581405518630272329 : Int) = (642858241886629969225 : Int) * 524401164573 * 524401164573 := rfl
  have hBridge8 : (q11EdgeS003G021082E2LogY * q11EdgeS003G021082E2LogY) = N3.frac (642858241886629969225) (274996581405518630272329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G021082E2LogY ^ 2) = (q11EdgeS003G021082E2LogY * q11EdgeS003G021082E2LogY) := pow_two q11EdgeS003G021082E2LogY
  have hBridge10 : (q11EdgeS003G021082E2LogY ^ 2) = N3.frac (642858241886629969225) (274996581405518630272329) := hBridge9.trans hBridge8
  have hInt11 : (20796099416018599578787435303848985373686677645861702337451488058267289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (274996581405518630272329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5718856245974417266765628347890554148404921462350446847671049407356829923844646500513942546081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (265671916510461802052229945401419398479405250892827284228265625 : Int) * (642858241886629969225 : Int) * (5718856245974417266765628347890554148404921462350446847671049407356829923844646500513942546081 : Int) = (170789381166567015324604249772389191743632445860239716851200740956813103968875390625 : Int) * 20796099416018599578787435303848985373686677645861702337451488058267289 * 274996581405518630272329 := rfl
  have hBridge15 : (q11EdgeS003G021082E2LogP3 * (q11EdgeS003G021082E2LogY ^ 2)) = N3.frac (170789381166567015324604249772389191743632445860239716851200740956813103968875390625) (5718856245974417266765628347890554148404921462350446847671049407356829923844646500513942546081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5718856245974417266765628347890554148404921462350446847671049407356829923844646500513942546081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5718856245974417266765628347890554148404921462350446847671049407356829923844646500513942546081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (170789381166567015324604249772389191743632445860239716851200740956813103968875390625 : Int) * 5718856245974417266765628347890554148404921462350446847671049407356829923844646500513942546081 = (170789381166567015324604249772389191743632445860239716851200740956813103968875390625 : Int) * 5718856245974417266765628347890554148404921462350446847671049407356829923844646500513942546081 := rfl
  have hBridge19 : (q11EdgeS003G021082E2LogP3 * (q11EdgeS003G021082E2LogY ^ 2)) = q11EdgeS003G021082E2LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G021082E2LogY ^ 2) 3 q11EdgeS003G021082E2LogP3 q11EdgeS003G021082E2LogP4 q11EdgeS003G021082E2LogP3_exact hBridge19
theorem q11EdgeS003G021082E2LogP5_exact : (q11EdgeS003G021082E2LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G021082E2LogP5 := by
  have hBridge1 : q11EdgeS003G021082E2LogP5 = N3.frac (109793361309644783247865239425956735532720919426620895776076785872296355842017751791376103572703603515625) (1572665917192562513419811831663690171573477716274560264282680042181021961968830968711512461056106963084940448661692649) := rfl
  have hBridge2 : q11EdgeS003G021082E2LogP4 = N3.frac (170789381166567015324604249772389191743632445860239716851200740956813103968875390625) (5718856245974417266765628347890554148404921462350446847671049407356829923844646500513942546081) := rfl
  have hBridge3 : q11EdgeS003G021082E2LogY = N3.frac (-25354649315) (524401164573) := rfl
  have hInt4 : (524401164573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (524401164573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (274996581405518630272329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-25354649315 : Int) * (-25354649315 : Int) * (274996581405518630272329 : Int) = (642858241886629969225 : Int) * 524401164573 * 524401164573 := rfl
  have hBridge8 : (q11EdgeS003G021082E2LogY * q11EdgeS003G021082E2LogY) = N3.frac (642858241886629969225) (274996581405518630272329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G021082E2LogY ^ 2) = (q11EdgeS003G021082E2LogY * q11EdgeS003G021082E2LogY) := pow_two q11EdgeS003G021082E2LogY
  have hBridge10 : (q11EdgeS003G021082E2LogY ^ 2) = N3.frac (642858241886629969225) (274996581405518630272329) := hBridge9.trans hBridge8
  have hInt11 : (5718856245974417266765628347890554148404921462350446847671049407356829923844646500513942546081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (274996581405518630272329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1572665917192562513419811831663690171573477716274560264282680042181021961968830968711512461056106963084940448661692649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (170789381166567015324604249772389191743632445860239716851200740956813103968875390625 : Int) * (642858241886629969225 : Int) * (1572665917192562513419811831663690171573477716274560264282680042181021961968830968711512461056106963084940448661692649 : Int) = (109793361309644783247865239425956735532720919426620895776076785872296355842017751791376103572703603515625 : Int) * 5718856245974417266765628347890554148404921462350446847671049407356829923844646500513942546081 * 274996581405518630272329 := rfl
  have hBridge15 : (q11EdgeS003G021082E2LogP4 * (q11EdgeS003G021082E2LogY ^ 2)) = N3.frac (109793361309644783247865239425956735532720919426620895776076785872296355842017751791376103572703603515625) (1572665917192562513419811831663690171573477716274560264282680042181021961968830968711512461056106963084940448661692649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1572665917192562513419811831663690171573477716274560264282680042181021961968830968711512461056106963084940448661692649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1572665917192562513419811831663690171573477716274560264282680042181021961968830968711512461056106963084940448661692649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (109793361309644783247865239425956735532720919426620895776076785872296355842017751791376103572703603515625 : Int) * 1572665917192562513419811831663690171573477716274560264282680042181021961968830968711512461056106963084940448661692649 = (109793361309644783247865239425956735532720919426620895776076785872296355842017751791376103572703603515625 : Int) * 1572665917192562513419811831663690171573477716274560264282680042181021961968830968711512461056106963084940448661692649 := rfl
  have hBridge19 : (q11EdgeS003G021082E2LogP4 * (q11EdgeS003G021082E2LogY ^ 2)) = q11EdgeS003G021082E2LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G021082E2LogY ^ 2) 4 q11EdgeS003G021082E2LogP4 q11EdgeS003G021082E2LogP5 q11EdgeS003G021082E2LogP4_exact hBridge19
theorem q11EdgeS003G021082E2LogP6_exact : (q11EdgeS003G021082E2LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G021082E2LogP6 := by
  have hBridge1 : q11EdgeS003G021082E2LogP6 = N3.frac (70581567222341786252628574689150949525850445298058050404191641914482979096500638567666489144873537501482712050730195556640625) (432477750920929138435118804565354404577163957681274838529815424336401888272768756187211869143800231332290161781185681670666752947140967409521) := rfl
  have hBridge2 : q11EdgeS003G021082E2LogP5 = N3.frac (109793361309644783247865239425956735532720919426620895776076785872296355842017751791376103572703603515625) (1572665917192562513419811831663690171573477716274560264282680042181021961968830968711512461056106963084940448661692649) := rfl
  have hBridge3 : q11EdgeS003G021082E2LogY = N3.frac (-25354649315) (524401164573) := rfl
  have hInt4 : (524401164573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (524401164573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (274996581405518630272329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-25354649315 : Int) * (-25354649315 : Int) * (274996581405518630272329 : Int) = (642858241886629969225 : Int) * 524401164573 * 524401164573 := rfl
  have hBridge8 : (q11EdgeS003G021082E2LogY * q11EdgeS003G021082E2LogY) = N3.frac (642858241886629969225) (274996581405518630272329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G021082E2LogY ^ 2) = (q11EdgeS003G021082E2LogY * q11EdgeS003G021082E2LogY) := pow_two q11EdgeS003G021082E2LogY
  have hBridge10 : (q11EdgeS003G021082E2LogY ^ 2) = N3.frac (642858241886629969225) (274996581405518630272329) := hBridge9.trans hBridge8
  have hInt11 : (1572665917192562513419811831663690171573477716274560264282680042181021961968830968711512461056106963084940448661692649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (274996581405518630272329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (432477750920929138435118804565354404577163957681274838529815424336401888272768756187211869143800231332290161781185681670666752947140967409521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (109793361309644783247865239425956735532720919426620895776076785872296355842017751791376103572703603515625 : Int) * (642858241886629969225 : Int) * (432477750920929138435118804565354404577163957681274838529815424336401888272768756187211869143800231332290161781185681670666752947140967409521 : Int) = (70581567222341786252628574689150949525850445298058050404191641914482979096500638567666489144873537501482712050730195556640625 : Int) * 1572665917192562513419811831663690171573477716274560264282680042181021961968830968711512461056106963084940448661692649 * 274996581405518630272329 := rfl
  have hBridge15 : (q11EdgeS003G021082E2LogP5 * (q11EdgeS003G021082E2LogY ^ 2)) = N3.frac (70581567222341786252628574689150949525850445298058050404191641914482979096500638567666489144873537501482712050730195556640625) (432477750920929138435118804565354404577163957681274838529815424336401888272768756187211869143800231332290161781185681670666752947140967409521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (432477750920929138435118804565354404577163957681274838529815424336401888272768756187211869143800231332290161781185681670666752947140967409521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (432477750920929138435118804565354404577163957681274838529815424336401888272768756187211869143800231332290161781185681670666752947140967409521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (70581567222341786252628574689150949525850445298058050404191641914482979096500638567666489144873537501482712050730195556640625 : Int) * 432477750920929138435118804565354404577163957681274838529815424336401888272768756187211869143800231332290161781185681670666752947140967409521 = (70581567222341786252628574689150949525850445298058050404191641914482979096500638567666489144873537501482712050730195556640625 : Int) * 432477750920929138435118804565354404577163957681274838529815424336401888272768756187211869143800231332290161781185681670666752947140967409521 := rfl
  have hBridge19 : (q11EdgeS003G021082E2LogP5 * (q11EdgeS003G021082E2LogY ^ 2)) = q11EdgeS003G021082E2LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G021082E2LogY ^ 2) 5 q11EdgeS003G021082E2LogP5 q11EdgeS003G021082E2LogP6 q11EdgeS003G021082E2LogP5_exact hBridge19
def q11EdgeS003G021082E2LogPositive : QI := ⟨((-1630651893589 : Rat) / 1099511627776), ((-815325946793 : Rat) / 549755813888)⟩
theorem q11EdgeS003G021082E2LogPositive_exact : logPos q11EdgeS003G021082E2LogArgument q11EdgeS003G021082E2LogK = q11EdgeS003G021082E2LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G021082E2LogArgument q11EdgeS003G021082E2LogK q11EdgeS003G021082E2LogDown q11EdgeS003G021082E2LogUp q11EdgeS003G021082E2LogY q11EdgeS003G021082E2LogH0 q11EdgeS003G021082E2LogP6 q11EdgeS003G021082E2LogPositive
    q11EdgeS003G021082E2LogDown_exact q11EdgeS003G021082E2LogUp_exact q11EdgeS003G021082E2LogY_exact q11EdgeS003G021082E2LogH0_exact q11EdgeS003G021082E2LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G021082E2LogDown = N3.frac (249523257629) (274877906944) := rfl
  have hBridge5 : q11EdgeS003G021082E2LogUp = N3.frac (998093030517) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G021082E2LogY = N3.frac (-25354649315) (524401164573) := rfl
  have hBridge7 : q11EdgeS003G021082E2LogH0 = N3.frac (13465529943042188915587964286738279611741502442105446298301607565227100314698824227497952914679050474591414520804530972) (13455030624869701503702834559789349245684198239237904483307373694215410119066664954531828833480026239726712727438925997) := rfl
  have hBridge8 : q11EdgeS003G021082E2LogP6 = N3.frac (70581567222341786252628574689150949525850445298058050404191641914482979096500638567666489144873537501482712050730195556640625) (432477750920929138435118804565354404577163957681274838529815424336401888272768756187211869143800231332290161781185681670666752947140967409521) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (249523257629 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 249523257628 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G021082E2LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (524401164573 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 524401164572 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-25354649315 : Int) * 1 < (0 : Int) * 524401164573 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25354649314 rfl
  have hBridge16 : q11EdgeS003G021082E2LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G021082E2LogY) = N3.frac (25354649315) (524401164573) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-25354649315) (524401164573))
  have hInt18 : (524401164573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (13455030624869701503702834559789349245684198239237904483307373694215410119066664954531828833480026239726712727438925997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (7055833729047051364924655714874686541998612650840153175050524603964666259961367693979697134272425852447286231525993924559165104281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-25354649315 : Int) * (13465529943042188915587964286738279611741502442105446298301607565227100314698824227497952914679050474591414520804530972 : Int) * (7055833729047051364924655714874686541998612650840153175050524603964666259961367693979697134272425852447286231525993924559165104281 : Int) = (-341413789546466624204712971524993184742120150850799681145002139917084116813514828131036376032069440560449633084797654458116084180 : Int) * 524401164573 * 13455030624869701503702834559789349245684198239237904483307373694215410119066664954531828833480026239726712727438925997 := rfl
  have hBridge22 : (q11EdgeS003G021082E2LogY * q11EdgeS003G021082E2LogH0) = N3.frac (-341413789546466624204712971524993184742120150850799681145002139917084116813514828131036376032069440560449633084797654458116084180) (7055833729047051364924655714874686541998612650840153175050524603964666259961367693979697134272425852447286231525993924559165104281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (7055833729047051364924655714874686541998612650840153175050524603964666259961367693979697134272425852447286231525993924559165104281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7055833729047051364924655714874686541998612650840153175050524603964666259961367693979697134272425852447286231525993924559165104281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-341413789546466624204712971524993184742120150850799681145002139917084116813514828131036376032069440560449633084797654458116084180 : Int) * (7055833729047051364924655714874686541998612650840153175050524603964666259961367693979697134272425852447286231525993924559165104281 : Int) = (-682827579092933248409425943049986369484240301701599362290004279834168233627029656262072752064138881120899266169595308916232168360 : Int) * 1 * 7055833729047051364924655714874686541998612650840153175050524603964666259961367693979697134272425852447286231525993924559165104281 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G021082E2LogY * q11EdgeS003G021082E2LogH0)) = N3.frac (-682827579092933248409425943049986369484240301701599362290004279834168233627029656262072752064138881120899266169595308916232168360) (7055833729047051364924655714874686541998612650840153175050524603964666259961367693979697134272425852447286231525993924559165104281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (524401164573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (432477750920929138435118804565354404577163957681274838529815424336401888272768756187211869143800231332290161781185681670666752947140967409521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (226791836234847063434585835915683438848739781049622214080317739704747315926796167227702603388896925713519764177204347468850505498873203220350651408099533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (25354649315 : Int) * (70581567222341786252628574689150949525850445298058050404191641914482979096500638567666489144873537501482712050730195556640625 : Int) * (226791836234847063434585835915683438848739781049622214080317739704747315926796167227702603388896925713519764177204347468850505498873203220350651408099533 : Int) = (1789570885025574623506085508191707460327203567668852518510873086795771154528249234556747730145522773373595456581388598019994266357421875 : Int) * 524401164573 * 432477750920929138435118804565354404577163957681274838529815424336401888272768756187211869143800231332290161781185681670666752947140967409521 := rfl
  have hBridge32 : ((-q11EdgeS003G021082E2LogY) * q11EdgeS003G021082E2LogP6) = N3.frac (1789570885025574623506085508191707460327203567668852518510873086795771154528249234556747730145522773373595456581388598019994266357421875) (226791836234847063434585835915683438848739781049622214080317739704747315926796167227702603388896925713519764177204347468850505498873203220350651408099533) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (524401164573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (524401164573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (274996581405518630272329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-25354649315 : Int) * (-25354649315 : Int) * (274996581405518630272329 : Int) = (642858241886629969225 : Int) * 524401164573 * 524401164573 := rfl
  have hBridge37 : (q11EdgeS003G021082E2LogY * q11EdgeS003G021082E2LogY) = N3.frac (642858241886629969225) (274996581405518630272329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G021082E2LogY ^ 2) = (q11EdgeS003G021082E2LogY * q11EdgeS003G021082E2LogY) := pow_two q11EdgeS003G021082E2LogY
  have hBridge39 : (q11EdgeS003G021082E2LogY ^ 2) = N3.frac (642858241886629969225) (274996581405518630272329) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (274996581405518630272329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (274996581405518630272329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 274996581405518630272329 - (642858241886629969225 : Int) * 1) * (274996581405518630272329 : Int) = (274353723163632000303104 : Int) * 1 * 274996581405518630272329 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G021082E2LogY ^ 2)) = N3.frac (274353723163632000303104) (274996581405518630272329) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (226791836234847063434585835915683438848739781049622214080317739704747315926796167227702603388896925713519764177204347468850505498873203220350651408099533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (274996581405518630272329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (226261666003744516094344220893658819077302794294951969965746105755173400124079582834132907036963430060582391107268064886479037340725477859046856440414208 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (274353723163632000303104 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1789570885025574623506085508191707460327203567668852518510873086795771154528249234556747730145522773373595456581388598019994266357421875 : Int) * 274996581405518630272329 * (226261666003744516094344220893658819077302794294951969965746105755173400124079582834132907036963430060582391107268064886479037340725477859046856440414208 : Int) = (1789570885025574623506085508191707460327203567668852518510873086795771154528249234556747730145522773373595456581388598019994266357421875 : Int) * 226791836234847063434585835915683438848739781049622214080317739704747315926796167227702603388896925713519764177204347468850505498873203220350651408099533 * (274353723163632000303104 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G021082E2LogY) * q11EdgeS003G021082E2LogP6) / ((1 : Rat) - (q11EdgeS003G021082E2LogY ^ 2))) = N3.frac (1789570885025574623506085508191707460327203567668852518510873086795771154528249234556747730145522773373595456581388598019994266357421875) (226261666003744516094344220893658819077302794294951969965746105755173400124079582834132907036963430060582391107268064886479037340725477859046856440414208) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (226261666003744516094344220893658819077302794294951969965746105755173400124079582834132907036963430060582391107268064886479037340725477859046856440414208 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (113130833001872258047172110446829409538651397147475984982873052877586700062039791417066453518481715030291195553634032443239518670362738929523428220207104 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (1789570885025574623506085508191707460327203567668852518510873086795771154528249234556747730145522773373595456581388598019994266357421875 : Int) * (113130833001872258047172110446829409538651397147475984982873052877586700062039791417066453518481715030291195553634032443239518670362738929523428220207104 : Int) = (1789570885025574623506085508191707460327203567668852518510873086795771154528249234556747730145522773373595456581388598019994266357421875 : Int) * 1 * 226261666003744516094344220893658819077302794294951969965746105755173400124079582834132907036963430060582391107268064886479037340725477859046856440414208 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G021082E2LogY) * q11EdgeS003G021082E2LogP6) / ((1 : Rat) - (q11EdgeS003G021082E2LogY ^ 2)))) = N3.frac (1789570885025574623506085508191707460327203567668852518510873086795771154528249234556747730145522773373595456581388598019994266357421875) (113130833001872258047172110446829409538651397147475984982873052877586700062039791417066453518481715030291195553634032443239518670362738929523428220207104) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (-2 : Rat) = N3.frac (-2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (-2 : Int)
  have hBridge61 : (q11EdgeS003G021082E2LogK : Rat) = (-2 : Rat) := by simp only [q11EdgeS003G021082E2LogK, Int.cast_ofNat, Int.cast_neg]
  have hBridge62 : (q11EdgeS003G021082E2LogK : Rat) = N3.frac (-2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (-2 : Int) * 1 < (0 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hBridge66 : (q11EdgeS003G021082E2LogK : Rat) < (0 : Rat) := by simpa only [hBridge62, hBridge1] using N3.lt hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((998093030517 : Int) * 274877906944 - (249523257629 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge71 : (q11EdgeS003G021082E2LogUp - q11EdgeS003G021082E2LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (998093030516 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (249523257629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 274877906944 * (998093030516 : Int) = (1 : Int) * 1099511627776 * (249523257629 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G021082E2LogUp - q11EdgeS003G021082E2LogDown) / q11EdgeS003G021082E2LogDown) = N3.frac (1) (998093030516) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (7055833729047051364924655714874686541998612650840153175050524603964666259961367693979697134272425852447286231525993924559165104281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (113130833001872258047172110446829409538651397147475984982873052877586700062039791417066453518481715030291195553634032443239518670362738929523428220207104 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (8711074141144163869632252504405864534476157580355650843681225071574175904777063939114116920923092057332422057629820498129442937617930897573303972955947008 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-682827579092933248409425943049986369484240301701599362290004279834168233627029656262072752064138881120899266169595308916232168360 : Int) * 113130833001872258047172110446829409538651397147475984982873052877586700062039791417066453518481715030291195553634032443239518670362738929523428220207104 - (1789570885025574623506085508191707460327203567668852518510873086795771154528249234556747730145522773373595456581388598019994266357421875 : Int) * 7055833729047051364924655714874686541998612650840153175050524603964666259961367693979697134272425852447286231525993924559165104281) * (8711074141144163869632252504405864534476157580355650843681225071574175904777063939114116920923092057332422057629820498129442937617930897573303972955947008 : Int) = (-843013298713300528240164215194740133596938303396128284767615626522012364519003222974185855685059111318537419489944281240210632543026300890289707735136855 : Int) * 7055833729047051364924655714874686541998612650840153175050524603964666259961367693979697134272425852447286231525993924559165104281 * 113130833001872258047172110446829409538651397147475984982873052877586700062039791417066453518481715030291195553634032443239518670362738929523428220207104 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G021082E2LogY * q11EdgeS003G021082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS003G021082E2LogY) * q11EdgeS003G021082E2LogP6) / ((1 : Rat) - (q11EdgeS003G021082E2LogY ^ 2))))) = N3.frac (-843013298713300528240164215194740133596938303396128284767615626522012364519003222974185855685059111318537419489944281240210632543026300890289707735136855) (8711074141144163869632252504405864534476157580355650843681225071574175904777063939114116920923092057332422057629820498129442937617930897573303972955947008) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (-2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (-346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G021082E2LogK : Rat) * L2.hi) = N3.frac (-346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (8711074141144163869632252504405864534476157580355650843681225071574175904777063939114116920923092057332422057629820498129442937617930897573303972955947008 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (4153763838359910902801634075358326213110045232942414686050999198710525467289478272969301662885232952753268269362364052834245175179448555742885576704000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-843013298713300528240164215194740133596938303396128284767615626522012364519003222974185855685059111318537419489944281240210632543026300890289707735136855 : Int) * 250000000000000000000 + (-346573590279972654709 : Int) * 8711074141144163869632252504405864534476157580355650843681225071574175904777063939114116920923092057332422057629820498129442937617930897573303972955947008) * (4153763838359910902801634075358326213110045232942414686050999198710525467289478272969301662885232952753268269362364052834245175179448555742885576704000000000000000000000 : Int) = (-6160319452227949647082970629310951697144010334747554308530846501081276602115224011328208867518880771806474305901699988887426404935062108472248586951642531202339068868419 : Int) * 8711074141144163869632252504405864534476157580355650843681225071574175904777063939114116920923092057332422057629820498129442937617930897573303972955947008 * 250000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G021082E2LogY * q11EdgeS003G021082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS003G021082E2LogY) * q11EdgeS003G021082E2LogP6) / ((1 : Rat) - (q11EdgeS003G021082E2LogY ^ 2))))) + ((q11EdgeS003G021082E2LogK : Rat) * L2.hi)) = N3.frac (-6160319452227949647082970629310951697144010334747554308530846501081276602115224011328208867518880771806474305901699988887426404935062108472248586951642531202339068868419) (4153763838359910902801634075358326213110045232942414686050999198710525467289478272969301662885232952753268269362364052834245175179448555742885576704000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (7055833729047051364924655714874686541998612650840153175050524603964666259961367693979697134272425852447286231525993924559165104281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (113130833001872258047172110446829409538651397147475984982873052877586700062039791417066453518481715030291195553634032443239518670362738929523428220207104 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (8711074141144163869632252504405864534476157580355650843681225071574175904777063939114116920923092057332422057629820498129442937617930897573303972955947008 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-682827579092933248409425943049986369484240301701599362290004279834168233627029656262072752064138881120899266169595308916232168360 : Int) * 113130833001872258047172110446829409538651397147475984982873052877586700062039791417066453518481715030291195553634032443239518670362738929523428220207104 + (1789570885025574623506085508191707460327203567668852518510873086795771154528249234556747730145522773373595456581388598019994266357421875 : Int) * 7055833729047051364924655714874686541998612650840153175050524603964666259961367693979697134272425852447286231525993924559165104281) * (8711074141144163869632252504405864534476157580355650843681225071574175904777063939114116920923092057332422057629820498129442937617930897573303972955947008 : Int) = (-843013298713300252646247921256248113659770041873179394378266205518724513844547856425428058334676989579386977079437181706510319009182205811172688692168105 : Int) * 7055833729047051364924655714874686541998612650840153175050524603964666259961367693979697134272425852447286231525993924559165104281 * 113130833001872258047172110446829409538651397147475984982873052877586700062039791417066453518481715030291195553634032443239518670362738929523428220207104 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G021082E2LogY * q11EdgeS003G021082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS003G021082E2LogY) * q11EdgeS003G021082E2LogP6) / ((1 : Rat) - (q11EdgeS003G021082E2LogY ^ 2))))) = N3.frac (-843013298713300252646247921256248113659770041873179394378266205518724513844547856425428058334676989579386977079437181706510319009182205811172688692168105) (8711074141144163869632252504405864534476157580355650843681225071574175904777063939114116920923092057332422057629820498129442937617930897573303972955947008) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (8711074141144163869632252504405864534476157580355650843681225071574175904777063939114116920923092057332422057629820498129442937617930897573303972955947008 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (998093030516 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (8711074141144163869632252504405864534476157580355650843681225071574175904777063939114116920923092057332422057629820498129442937617930897573303972955947008 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-843013298713300252646247921256248113659770041873179394378266205518724513844547856425428058334676989579386977079437181706510319009182205811172688692168105 : Int) * 998093030516 + (1 : Int) * 8711074141144163869632252504405864534476157580355650843681225071574175904777063939114116920923092057332422057629820498129442937617930897573303972955947008) * (8711074141144163869632252504405864534476157580355650843681225071574175904777063939114116920923092057332422057629820498129442937617930897573303972955947008 : Int) = (-843013298704572535013913927729264049013529513395572407296199871973308414743906437489914510295583753818837700019673529119144013322177829873266707209045417 : Int) * 8711074141144163869632252504405864534476157580355650843681225071574175904777063939114116920923092057332422057629820498129442937617930897573303972955947008 * 998093030516 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G021082E2LogY * q11EdgeS003G021082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS003G021082E2LogY) * q11EdgeS003G021082E2LogP6) / ((1 : Rat) - (q11EdgeS003G021082E2LogY ^ 2))))) + ((q11EdgeS003G021082E2LogUp - q11EdgeS003G021082E2LogDown) / q11EdgeS003G021082E2LogDown)) = N3.frac (-843013298704572535013913927729264049013529513395572407296199871973308414743906437489914510295583753818837700019673529119144013322177829873266707209045417) (8711074141144163869632252504405864534476157580355650843681225071574175904777063939114116920923092057332422057629820498129442937617930897573303972955947008) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (-2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (-693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G021082E2LogK : Rat) * L2.lo) = N3.frac (-693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (8711074141144163869632252504405864534476157580355650843681225071574175904777063939114116920923092057332422057629820498129442937617930897573303972955947008 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (4153763838359910902801634075358326213110045232942414686050999198710525467289478272969301662885232952753268269362364052834245175179448555742885576704000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-843013298704572535013913927729264049013529513395572407296199871973308414743906437489914510295583753818837700019673529119144013322177829873266707209045417 : Int) * 500000000000000000000 + (-693147180559945309417 : Int) * 8711074141144163869632252504405864534476157580355650843681225071574175904777063939114116920923092057332422057629820498129442937617930897573303972955947008) * (4153763838359910902801634075358326213110045232942414686050999198710525467289478272969301662885232952753268269362364052834245175179448555742885576704000000000000000000000 : Int) = (-6160319452223787815587841789938429146407261975539748862602097383368580883606284632767465679996455365647107720498201846532589243233808164068942633734456890964937770371261 : Int) * 8711074141144163869632252504405864534476157580355650843681225071574175904777063939114116920923092057332422057629820498129442937617930897573303972955947008 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G021082E2LogY * q11EdgeS003G021082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS003G021082E2LogY) * q11EdgeS003G021082E2LogP6) / ((1 : Rat) - (q11EdgeS003G021082E2LogY ^ 2))))) + ((q11EdgeS003G021082E2LogUp - q11EdgeS003G021082E2LogDown) / q11EdgeS003G021082E2LogDown)) + ((q11EdgeS003G021082E2LogK : Rat) * L2.lo)) = N3.frac (-6160319452223787815587841789938429146407261975539748862602097383368580883606284632767465679996455365647107720498201846532589243233808164068942633734456890964937770371261) (4153763838359910902801634075358326213110045232942414686050999198710525467289478272969301662885232952753268269362364052834245175179448555742885576704000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (4153763838359910902801634075358326213110045232942414686050999198710525467289478272969301662885232952753268269362364052834245175179448555742885576704000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (-1630651893589 : Int) * 4153763838359910902801634075358326213110045232942414686050999198710525467289478272969301662885232952753268269362364052834245175179448555742885576704000000000000000000000 ≤ (-6160319452227949647082970629310951697144010334747554308530846501081276602115224011328208867518880771806474305901699988887426404935062108472248586951642531202339068868419 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3792043491649363463238165314950242488141018195431628491771459432984587626905994538569503769894902406749938136531019542300951836966861905217552071499299969804458950393856 rfl
  have hInt115 : (-6160319452227949647082970629310951697144010334747554308530846501081276602115224011328208867518880771806474305901699988887426404935062108472248586951642531202339068868419 : Int) * 1099511627776 < ((-1630651893589 : Int)+1) * 4153763838359910902801634075358326213110045232942414686050999198710525467289478272969301662885232952753268269362364052834245175179448555742885576704000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 361720346710547439563468760408083724969027037510786194279539765725937840383483734399797892990330546003330132831344510533293338212586650525333505204700030195541049606143 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G021082E2LogY * q11EdgeS003G021082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS003G021082E2LogY) * q11EdgeS003G021082E2LogP6) / ((1 : Rat) - (q11EdgeS003G021082E2LogY ^ 2))))) + ((q11EdgeS003G021082E2LogK : Rat) * L2.hi))) = N3.frac (-1630651893589) 1099511627776 := root129_rdn_cert (-1630651893589 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (4153763838359910902801634075358326213110045232942414686050999198710525467289478272969301662885232952753268269362364052834245175179448555742885576704000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((-1630651893586 : Int)-1) * 4153763838359910902801634075358326213110045232942414686050999198710525467289478272969301662885232952753268269362364052834245175179448555742885576704000000000000000000000 < (-6160319452223787815587841789938429146407261975539748862602097383368580883606284632767465679996455365647107720498201846532589243233808164068942633734456890964937770371261 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 60497936668075650958805372063326555792251427383293651479364394313364420955656197715671273947527287346565862965468886193911317827498451310868273089124756550714040254463 rfl
  have hInt119 : (-6160319452223787815587841789938429146407261975539748862602097383368580883606284632767465679996455365647107720498201846532589243233808164068942633734456890964937770371261 : Int) * 1099511627776 ≤ (-1630651893586 : Int) * 4153763838359910902801634075358326213110045232942414686050999198710525467289478272969301662885232952753268269362364052834245175179448555742885576704000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4093265901691835251842828703294999657317793805559121034571634804397161046333822075253630388937705665406702406396895166640333857351950104432017303614875243449285959745536 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G021082E2LogY * q11EdgeS003G021082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS003G021082E2LogY) * q11EdgeS003G021082E2LogP6) / ((1 : Rat) - (q11EdgeS003G021082E2LogY ^ 2))))) + ((q11EdgeS003G021082E2LogUp - q11EdgeS003G021082E2LogDown) / q11EdgeS003G021082E2LogDown)) + ((q11EdgeS003G021082E2LogK : Rat) * L2.lo))) = N3.frac (-1630651893586) 1099511627776 := root129_rup_cert (-1630651893586 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G021082E2LogPositive.lo = N3.frac (-1630651893589) (1099511627776) := rfl
  have hBridge122 : q11EdgeS003G021082E2LogPositive.hi = N3.frac (-815325946793) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (-1630651893589 : Int) * 1099511627776 = (-1630651893589 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G021082E2LogY * q11EdgeS003G021082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS003G021082E2LogY) * q11EdgeS003G021082E2LogP6) / ((1 : Rat) - (q11EdgeS003G021082E2LogY ^ 2))))) + ((q11EdgeS003G021082E2LogK : Rat) * L2.hi))) = q11EdgeS003G021082E2LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (-1630651893586 : Int) * 549755813888 = (-815325946793 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G021082E2LogY * q11EdgeS003G021082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS003G021082E2LogY) * q11EdgeS003G021082E2LogP6) / ((1 : Rat) - (q11EdgeS003G021082E2LogY ^ 2))))) + ((q11EdgeS003G021082E2LogUp - q11EdgeS003G021082E2LogDown) / q11EdgeS003G021082E2LogDown)) + ((q11EdgeS003G021082E2LogK : Rat) * L2.lo))) = q11EdgeS003G021082E2LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_neg (not_le_of_gt hBridge66), abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G021082E2LogValue : QI := ⟨((-1630651893589 : Rat) / 1099511627776), ((-815325946793 : Rat) / 549755813888)⟩
theorem q11EdgeS003G021082E2LogValue_exact : logI q11EdgeS003G021082E2LogArgument = q11EdgeS003G021082E2LogValue := by
  refine q11LogI082_exact q11EdgeS003G021082E2LogArgument q11EdgeS003G021082E2LogK q11EdgeS003G021082E2LogPositive q11EdgeS003G021082E2LogValue q11EdgeS003G021082E2LogK_exact q11EdgeS003G021082E2LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G021082E2LogArgument = N3.frac (5899725298467404592824742903077200542550241) (25996841448704501507676213099570156025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25996841448704501507676213099570156025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25996841448704501507676213099570156024999999 rfl
  have hInt7 : (0 : Int) * 25996841448704501507676213099570156025000000 < (5899725298467404592824742903077200542550241 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5899725298467404592824742903077200542550240 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G021082E2LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G021082E2LogPositive.lo = N3.frac (-1630651893589) (1099511627776) := rfl
  have hBridge10 : q11EdgeS003G021082E2LogPositive.hi = N3.frac (-815325946793) (549755813888) := rfl
  have hBridge11 : q11EdgeS003G021082E2LogValue.lo = N3.frac (-1630651893589) (1099511627776) := rfl
  have hBridge12 : q11EdgeS003G021082E2LogValue.hi = N3.frac (-815325946793) (549755813888) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (-1630651893589 : Int) * 1099511627776 = (-1630651893589 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS003G021082E2LogPositive.lo = q11EdgeS003G021082E2LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (-815325946793 : Int) * 549755813888 = (-815325946793 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS003G021082E2LogPositive.hi = q11EdgeS003G021082E2LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G021082E2AtanMagnitude : Rat := ((1819754225132225831921 : Rat) / 1608794535850000000000)
def q11EdgeS003G021082E2AtanReduced : Rat := ((1608794535850000000000 : Rat) / 1819754225132225831921)
def q11EdgeS003G021082E2AtanRatio : Rat := ((975915468003322504237 : Rat) / 12105400508078903327684)
def q11EdgeS003G021082E2AtanDown : Rat := ((44320318195 : Rat) / 549755813888)
def q11EdgeS003G021082E2AtanUp : Rat := ((88640636391 : Rat) / 1099511627776)
def q11EdgeS003G021082E2AtanIndex : Nat := 3
theorem q11EdgeS003G021082E2AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G021082E2AtanArgument = q11EdgeS003G021082E2AtanMagnitude := by
  have hBridge1 : q11EdgeS003G021082E2AtanArgument = N3.frac (1819754225132225831921) (1608794535850000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1608794535850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1608794535849999999999 rfl
  have hInt5 : (0 : Int) * 1608794535850000000000 ≤ (1819754225132225831921 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1819754225132225831921 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G021082E2AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G021082E2AtanMagnitude = N3.frac (1819754225132225831921) (1608794535850000000000) := rfl
  have hInt8 : (1608794535850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1608794535850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1819754225132225831921 : Int) * 1608794535850000000000 = (1819754225132225831921 : Int) * 1608794535850000000000 := rfl
  have hBridge11 : q11EdgeS003G021082E2AtanArgument = q11EdgeS003G021082E2AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G021082E2AtanReduced_exact : q11AtanPArg082 q11EdgeS003G021082E2AtanMagnitude = q11EdgeS003G021082E2AtanReduced := by
  have hBridge1 : q11EdgeS003G021082E2AtanMagnitude = N3.frac (1819754225132225831921) (1608794535850000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1608794535850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1608794535849999999999 rfl
  have hInt5 : (1 : Int) * 1608794535850000000000 < (1819754225132225831921 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 210959689282225831920 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G021082E2AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1608794535850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1819754225132225831921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1819754225132225831921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 1608794535850000000000 * (1819754225132225831921 : Int) = (1608794535850000000000 : Int) * 1 * (1819754225132225831921 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G021082E2AtanMagnitude) = N3.frac (1608794535850000000000) (1819754225132225831921) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G021082E2AtanReduced = N3.frac (1608794535850000000000) (1819754225132225831921) := rfl
  have hInt14 : (1819754225132225831921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1819754225132225831921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1608794535850000000000 : Int) * 1819754225132225831921 = (1608794535850000000000 : Int) * 1819754225132225831921 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G021082E2AtanMagnitude) = q11EdgeS003G021082E2AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G021082E2AtanIndex_exact : atIdx q11EdgeS003G021082E2AtanReduced = q11EdgeS003G021082E2AtanIndex := by
  have hBridge1 : q11EdgeS003G021082E2AtanReduced = N3.frac (1608794535850000000000) (1819754225132225831921) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (1819754225132225831921 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1819754225132225831920 rfl
  have hInt12 : (1 : Int) * 1819754225132225831921 ≤ (1608794535850000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11050602061667774168079 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G021082E2AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (1819754225132225831921 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1819754225132225831920 rfl
  have hInt24 : (3 : Int) * 1819754225132225831921 ≤ (1608794535850000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7411093611403322504237 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS003G021082E2AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt35 : 0 < (1819754225132225831921 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1819754225132225831920 rfl
  have hInt36 : (5 : Int) * 1819754225132225831921 ≤ (1608794535850000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3771585161138870840395 rfl
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS003G021082E2AtanReduced := by simpa only [hBridge33, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_neg (not_lt_of_ge hBridge37), q11EdgeS003G021082E2AtanIndex]
theorem q11EdgeS003G021082E2AtanRatio_exact : (q11EdgeS003G021082E2AtanReduced - (q11EdgeS003G021082E2AtanIndex : Rat) / 4) / (1 + q11EdgeS003G021082E2AtanReduced * ((q11EdgeS003G021082E2AtanIndex : Rat) / 4)) = q11EdgeS003G021082E2AtanRatio := by
  have hBridge1 : q11EdgeS003G021082E2AtanReduced = N3.frac (1608794535850000000000) (1819754225132225831921) := rfl
  have hBridge2 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge3 : (q11EdgeS003G021082E2AtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS003G021082E2AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS003G021082E2AtanIndex : Rat) = N3.frac (3) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G021082E2AtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (1819754225132225831921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7279016900528903327684 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1608794535850000000000 : Int) * 4 - (3 : Int) * 1819754225132225831921) * (7279016900528903327684 : Int) = (975915468003322504237 : Int) * 1819754225132225831921 * 4 := rfl
  have hBridge16 : (q11EdgeS003G021082E2AtanReduced - ((q11EdgeS003G021082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (975915468003322504237) (7279016900528903327684) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (1819754225132225831921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1819754225132225831921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1608794535850000000000 : Int) * (3 : Int) * (1819754225132225831921 : Int) = (1206595901887500000000 : Int) * 1819754225132225831921 * 4 := rfl
  have hBridge22 : (q11EdgeS003G021082E2AtanReduced * ((q11EdgeS003G021082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (1206595901887500000000) (1819754225132225831921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1819754225132225831921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1819754225132225831921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1819754225132225831921 + (1206595901887500000000 : Int) * 1) * (1819754225132225831921 : Int) = (3026350127019725831921 : Int) * 1 * 1819754225132225831921 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G021082E2AtanReduced * ((q11EdgeS003G021082E2AtanIndex : Rat) / (4 : Rat)))) = N3.frac (3026350127019725831921) (1819754225132225831921) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (7279016900528903327684 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1819754225132225831921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (12105400508078903327684 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3026350127019725831921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (975915468003322504237 : Int) * 1819754225132225831921 * (12105400508078903327684 : Int) = (975915468003322504237 : Int) * 7279016900528903327684 * (3026350127019725831921 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G021082E2AtanReduced - ((q11EdgeS003G021082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G021082E2AtanReduced * ((q11EdgeS003G021082E2AtanIndex : Rat) / (4 : Rat))))) = N3.frac (975915468003322504237) (12105400508078903327684) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G021082E2AtanRatio = N3.frac (975915468003322504237) (12105400508078903327684) := rfl
  have hInt35 : (12105400508078903327684 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (12105400508078903327684 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (975915468003322504237 : Int) * 12105400508078903327684 = (975915468003322504237 : Int) * 12105400508078903327684 := rfl
  have hBridge38 : ((q11EdgeS003G021082E2AtanReduced - ((q11EdgeS003G021082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G021082E2AtanReduced * ((q11EdgeS003G021082E2AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G021082E2AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G021082E2AtanDown_exact : rdn q11EdgeS003G021082E2AtanRatio = q11EdgeS003G021082E2AtanDown := by
  have hBridge1 : q11EdgeS003G021082E2AtanRatio = N3.frac (975915468003322504237) (12105400508078903327684) := rfl
  have hInt2 : 0 < (12105400508078903327684 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (88640636390 : Int) * 12105400508078903327684 ≤ (975915468003322504237 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4166643910718062066152 rfl
  have hInt4 : (975915468003322504237 : Int) * 1099511627776 < ((88640636390 : Int)+1) * 12105400508078903327684 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7938756597360841261531 rfl
  have hBridge5 : (rdn q11EdgeS003G021082E2AtanRatio) = N3.frac (88640636390) 1099511627776 := root129_rdn_cert (88640636390 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G021082E2AtanDown = N3.frac (44320318195) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (88640636390 : Int) * 549755813888 = (44320318195 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G021082E2AtanRatio) = q11EdgeS003G021082E2AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G021082E2AtanUp_exact : rup q11EdgeS003G021082E2AtanRatio = q11EdgeS003G021082E2AtanUp := by
  have hBridge1 : q11EdgeS003G021082E2AtanRatio = N3.frac (975915468003322504237) (12105400508078903327684) := rfl
  have hInt2 : 0 < (12105400508078903327684 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((88640636391 : Int)-1) * 12105400508078903327684 < (975915468003322504237 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4166643910718062066151 rfl
  have hInt4 : (975915468003322504237 : Int) * 1099511627776 ≤ (88640636391 : Int) * 12105400508078903327684 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7938756597360841261532 rfl
  have hBridge5 : (rup q11EdgeS003G021082E2AtanRatio) = N3.frac (88640636391) 1099511627776 := root129_rup_cert (88640636391 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G021082E2AtanUp = N3.frac (88640636391) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (88640636391 : Int) * 1099511627776 = (88640636391 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G021082E2AtanRatio) = q11EdgeS003G021082E2AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G021082E2AtanH0 : Rat := ((1743786511267150293613020438736496904918616706242849500182893353894820297925964904422477297222939342945766415462923480457 : Rat) / (693 * 2 ^ 390))
def q11EdgeS003G021082E2AtanH1 : Rat := ((1919913248028810883639788323653173728672919748050652099856702036067928380173105282097869139701791 : Rat) / (693 * 2 ^ 312))
def q11EdgeS003G021082E2AtanH2 : Rat := ((19043271644130411120734461462864070478672341224158389946442511352576108637 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS003G021082E2AtanH3 : Rat := ((8997571841184710525291769296070221332284000497839 : Rat) / (693 * 2 ^ 156))
def q11EdgeS003G021082E2AtanH4 : Rat := ((3306867388496075797919759 : Rat) / (99 * 2 ^ 78))
def q11EdgeS003G021082E2AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G021082E2AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G021082E2AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G021082E2AtanP1 : Rat := ((1964290604906048058025 : Rat) / (1 * 2 ^ 78))
def q11EdgeS003G021082E2AtanP2 : Rat := ((3858437580522168191122831677650873766900625 : Rat) / (1 * 2 ^ 156))
def q11EdgeS003G021082E2AtanP3 : Rat := ((7579092689036118268373044529312436818487510859672227804408765625 : Rat) / (1 * 2 ^ 234))
def q11EdgeS003G021082E2AtanP4 : Rat := ((14887540562785763143690571901945644994939054640873238228069808382635659127818625390625 : Rat) / (1 * 2 ^ 312))
def q11EdgeS003G021082E2AtanP5 : Rat := ((29243456057637773823801348550836701485537894950480487617043694948827503909341865954876447977100738291015625 : Rat) / (1 * 2 ^ 390))
def q11EdgeS003G021082E2AtanP6 : Rat := ((57442645989000738128532267962876939444256670307036109453926579591501626445849156786758588046559455354967073403055964336181640625 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS003G021082E2AtanH6_exact : hsum (-q11EdgeS003G021082E2AtanDown ^ 2) 6 0 = q11EdgeS003G021082E2AtanH6 := by
  have hBridge1 : q11EdgeS003G021082E2AtanDown = N3.frac (44320318195) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (44320318195 : Int) * (44320318195 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1964290604906048058025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G021082E2AtanDown * q11EdgeS003G021082E2AtanDown) = N3.frac (1964290604906048058025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G021082E2AtanDown ^ 2) = (q11EdgeS003G021082E2AtanDown * q11EdgeS003G021082E2AtanDown) := pow_two q11EdgeS003G021082E2AtanDown
  have hBridge8 : (q11EdgeS003G021082E2AtanDown ^ 2) = N3.frac (1964290604906048058025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G021082E2AtanDown ^ 2)) = N3.frac (-1964290604906048058025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1964290604906048058025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G021082E2AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G021082E2AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G021082E2AtanH5_exact : hsum (-q11EdgeS003G021082E2AtanDown ^ 2) 5 1 = q11EdgeS003G021082E2AtanH5 := by
  have hBridge1 : q11EdgeS003G021082E2AtanDown = N3.frac (44320318195) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (44320318195 : Int) * (44320318195 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1964290604906048058025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G021082E2AtanDown * q11EdgeS003G021082E2AtanDown) = N3.frac (1964290604906048058025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G021082E2AtanDown ^ 2) = (q11EdgeS003G021082E2AtanDown * q11EdgeS003G021082E2AtanDown) := pow_two q11EdgeS003G021082E2AtanDown
  have hBridge8 : (q11EdgeS003G021082E2AtanDown ^ 2) = N3.frac (1964290604906048058025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G021082E2AtanDown ^ 2)) = N3.frac (-1964290604906048058025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1964290604906048058025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G021082E2AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G021082E2AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1964290604906048058025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G021082E2AtanDown ^ 2)) * q11EdgeS003G021082E2AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G021082E2AtanDown ^ 2)) * q11EdgeS003G021082E2AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G021082E2AtanDown ^ 2)) * q11EdgeS003G021082E2AtanH6)) = q11EdgeS003G021082E2AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G021082E2AtanDown ^ 2) 5 0 q11EdgeS003G021082E2AtanH6 q11EdgeS003G021082E2AtanH5 q11EdgeS003G021082E2AtanH6_exact hBridge33
private theorem root158SharedFracBridge_8142f35284393678 : q11EdgeS003G021082E2AtanH4 = N3.frac (3306867388496075797919759) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS003G021082E2AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G021082E2AtanH4_exact : hsum (-q11EdgeS003G021082E2AtanDown ^ 2) 4 2 = q11EdgeS003G021082E2AtanH4 := by
  have hBridge1 : q11EdgeS003G021082E2AtanDown = N3.frac (44320318195) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (44320318195 : Int) * (44320318195 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1964290604906048058025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G021082E2AtanDown * q11EdgeS003G021082E2AtanDown) = N3.frac (1964290604906048058025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G021082E2AtanDown ^ 2) = (q11EdgeS003G021082E2AtanDown * q11EdgeS003G021082E2AtanDown) := pow_two q11EdgeS003G021082E2AtanDown
  have hBridge8 : (q11EdgeS003G021082E2AtanDown ^ 2) = N3.frac (1964290604906048058025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G021082E2AtanDown ^ 2)) = N3.frac (-1964290604906048058025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1964290604906048058025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G021082E2AtanH4 = N3.frac (3306867388496075797919759) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_8142f35284393678
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G021082E2AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1964290604906048058025 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-1964290604906048058025 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G021082E2AtanDown ^ 2)) * q11EdgeS003G021082E2AtanH5) = N3.frac (-1964290604906048058025) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-1964290604906048058025 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3306867388496075797919759 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G021082E2AtanDown ^ 2)) * q11EdgeS003G021082E2AtanH5)) = N3.frac (3306867388496075797919759) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3306867388496075797919759 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3306867388496075797919759 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G021082E2AtanDown ^ 2)) * q11EdgeS003G021082E2AtanH5)) = q11EdgeS003G021082E2AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G021082E2AtanDown ^ 2) 4 1 q11EdgeS003G021082E2AtanH5 q11EdgeS003G021082E2AtanH4 q11EdgeS003G021082E2AtanH5_exact hBridge33
private theorem root158SharedFracBridge_28aa8aa92534a1ea : q11EdgeS003G021082E2AtanH3 = N3.frac (8997571841184710525291769296070221332284000497839) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS003G021082E2AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G021082E2AtanH3_exact : hsum (-q11EdgeS003G021082E2AtanDown ^ 2) 3 3 = q11EdgeS003G021082E2AtanH3 := by
  have hBridge1 : q11EdgeS003G021082E2AtanDown = N3.frac (44320318195) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (44320318195 : Int) * (44320318195 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1964290604906048058025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G021082E2AtanDown * q11EdgeS003G021082E2AtanDown) = N3.frac (1964290604906048058025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G021082E2AtanDown ^ 2) = (q11EdgeS003G021082E2AtanDown * q11EdgeS003G021082E2AtanDown) := pow_two q11EdgeS003G021082E2AtanDown
  have hBridge8 : (q11EdgeS003G021082E2AtanDown ^ 2) = N3.frac (1964290604906048058025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G021082E2AtanDown ^ 2)) = N3.frac (-1964290604906048058025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1964290604906048058025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G021082E2AtanH3 = N3.frac (8997571841184710525291769296070221332284000497839) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_28aa8aa92534a1ea
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G021082E2AtanH4 = N3.frac (3306867388496075797919759) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_8142f35284393678
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-1964290604906048058025 : Int) * (3306867388496075797919759 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-6495648542893040156218658051682835976726015975 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G021082E2AtanDown ^ 2)) * q11EdgeS003G021082E2AtanH4) = N3.frac (-6495648542893040156218658051682835976726015975) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-6495648542893040156218658051682835976726015975 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (8997571841184710525291769296070221332284000497839 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G021082E2AtanDown ^ 2)) * q11EdgeS003G021082E2AtanH4)) = N3.frac (8997571841184710525291769296070221332284000497839) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (8997571841184710525291769296070221332284000497839 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (8997571841184710525291769296070221332284000497839 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G021082E2AtanDown ^ 2)) * q11EdgeS003G021082E2AtanH4)) = q11EdgeS003G021082E2AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G021082E2AtanDown ^ 2) 3 2 q11EdgeS003G021082E2AtanH4 q11EdgeS003G021082E2AtanH3 q11EdgeS003G021082E2AtanH4_exact hBridge33
private theorem root158SharedFracBridge_88f4c9a9ea667440 : q11EdgeS003G021082E2AtanH2 = N3.frac (19043271644130411120734461462864070478672341224158389946442511352576108637) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS003G021082E2AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G021082E2AtanH2_exact : hsum (-q11EdgeS003G021082E2AtanDown ^ 2) 2 4 = q11EdgeS003G021082E2AtanH2 := by
  have hBridge1 : q11EdgeS003G021082E2AtanDown = N3.frac (44320318195) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (44320318195 : Int) * (44320318195 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1964290604906048058025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G021082E2AtanDown * q11EdgeS003G021082E2AtanDown) = N3.frac (1964290604906048058025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G021082E2AtanDown ^ 2) = (q11EdgeS003G021082E2AtanDown * q11EdgeS003G021082E2AtanDown) := pow_two q11EdgeS003G021082E2AtanDown
  have hBridge8 : (q11EdgeS003G021082E2AtanDown ^ 2) = N3.frac (1964290604906048058025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G021082E2AtanDown ^ 2)) = N3.frac (-1964290604906048058025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1964290604906048058025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G021082E2AtanH2 = N3.frac (19043271644130411120734461462864070478672341224158389946442511352576108637) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_88f4c9a9ea667440
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G021082E2AtanH3 = N3.frac (8997571841184710525291769296070221332284000497839) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_28aa8aa92534a1ea
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-1964290604906048058025 : Int) * (8997571841184710525291769296070221332284000497839 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-17673845834606339606936357473568815104426569339584316893601159159107975 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G021082E2AtanDown ^ 2)) * q11EdgeS003G021082E2AtanH3) = N3.frac (-17673845834606339606936357473568815104426569339584316893601159159107975) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-17673845834606339606936357473568815104426569339584316893601159159107975 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19043271644130411120734461462864070478672341224158389946442511352576108637 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G021082E2AtanDown ^ 2)) * q11EdgeS003G021082E2AtanH3)) = N3.frac (19043271644130411120734461462864070478672341224158389946442511352576108637) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19043271644130411120734461462864070478672341224158389946442511352576108637 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19043271644130411120734461462864070478672341224158389946442511352576108637 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G021082E2AtanDown ^ 2)) * q11EdgeS003G021082E2AtanH3)) = q11EdgeS003G021082E2AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G021082E2AtanDown ^ 2) 2 3 q11EdgeS003G021082E2AtanH3 q11EdgeS003G021082E2AtanH2 q11EdgeS003G021082E2AtanH3_exact hBridge33
private theorem root158SharedFracBridge_7b048f9ed4a520e6 : q11EdgeS003G021082E2AtanH1 = N3.frac (1919913248028810883639788323653173728672919748050652099856702036067928380173105282097869139701791) (((693 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS003G021082E2AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G021082E2AtanH1_exact : hsum (-q11EdgeS003G021082E2AtanDown ^ 2) 1 5 = q11EdgeS003G021082E2AtanH1 := by
  have hBridge1 : q11EdgeS003G021082E2AtanDown = N3.frac (44320318195) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (44320318195 : Int) * (44320318195 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1964290604906048058025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G021082E2AtanDown * q11EdgeS003G021082E2AtanDown) = N3.frac (1964290604906048058025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G021082E2AtanDown ^ 2) = (q11EdgeS003G021082E2AtanDown * q11EdgeS003G021082E2AtanDown) := pow_two q11EdgeS003G021082E2AtanDown
  have hBridge8 : (q11EdgeS003G021082E2AtanDown ^ 2) = N3.frac (1964290604906048058025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G021082E2AtanDown ^ 2)) = N3.frac (-1964290604906048058025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1964290604906048058025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G021082E2AtanH1 = N3.frac (1919913248028810883639788323653173728672919748050652099856702036067928380173105282097869139701791) (((693 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_7b048f9ed4a520e6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G021082E2AtanH2 = N3.frac (19043271644130411120734461462864070478672341224158389946442511352576108637) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_88f4c9a9ea667440
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-1964290604906048058025 : Int) * (19043271644130411120734461462864070478672341224158389946442511352576108637 : Int) * (((693 * 2 ^ 312 : Nat) : Int) : Int) = (-7481303915447823521344544023258062238114410794608798025198789740402700511769589211913055932385 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G021082E2AtanDown ^ 2)) * q11EdgeS003G021082E2AtanH2) = N3.frac (-7481303915447823521344544023258062238114410794608798025198789740402700511769589211913055932385) (((693 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 312 : Nat) : Int) + (-7481303915447823521344544023258062238114410794608798025198789740402700511769589211913055932385 : Int) * 3) * (((693 * 2 ^ 312 : Nat) : Int) : Int) = (1919913248028810883639788323653173728672919748050652099856702036067928380173105282097869139701791 : Int) * 3 * ((693 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G021082E2AtanDown ^ 2)) * q11EdgeS003G021082E2AtanH2)) = N3.frac (1919913248028810883639788323653173728672919748050652099856702036067928380173105282097869139701791) (((693 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1919913248028810883639788323653173728672919748050652099856702036067928380173105282097869139701791 : Int) * ((693 * 2 ^ 312 : Nat) : Int) = (1919913248028810883639788323653173728672919748050652099856702036067928380173105282097869139701791 : Int) * ((693 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G021082E2AtanDown ^ 2)) * q11EdgeS003G021082E2AtanH2)) = q11EdgeS003G021082E2AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G021082E2AtanDown ^ 2) 1 4 q11EdgeS003G021082E2AtanH2 q11EdgeS003G021082E2AtanH1 q11EdgeS003G021082E2AtanH2_exact hBridge33
private theorem root158SharedFracBridge_12661a134bd53a11 : q11EdgeS003G021082E2AtanH0 = N3.frac (1743786511267150293613020438736496904918616706242849500182893353894820297925964904422477297222939342945766415462923480457) (((693 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS003G021082E2AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G021082E2AtanH0_exact : hsum (-q11EdgeS003G021082E2AtanDown ^ 2) 0 6 = q11EdgeS003G021082E2AtanH0 := by
  have hBridge1 : q11EdgeS003G021082E2AtanDown = N3.frac (44320318195) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (44320318195 : Int) * (44320318195 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1964290604906048058025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G021082E2AtanDown * q11EdgeS003G021082E2AtanDown) = N3.frac (1964290604906048058025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G021082E2AtanDown ^ 2) = (q11EdgeS003G021082E2AtanDown * q11EdgeS003G021082E2AtanDown) := pow_two q11EdgeS003G021082E2AtanDown
  have hBridge8 : (q11EdgeS003G021082E2AtanDown ^ 2) = N3.frac (1964290604906048058025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G021082E2AtanDown ^ 2)) = N3.frac (-1964290604906048058025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1964290604906048058025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G021082E2AtanH0 = N3.frac (1743786511267150293613020438736496904918616706242849500182893353894820297925964904422477297222939342945766415462923480457) (((693 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_12661a134bd53a11
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G021082E2AtanH1 = N3.frac (1919913248028810883639788323653173728672919748050652099856702036067928380173105282097869139701791) (((693 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_7b048f9ed4a520e6
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-1964290604906048058025 : Int) * (1919913248028810883639788323653173728672919748050652099856702036067928380173105282097869139701791 : Int) * (((693 * 2 ^ 390 : Nat) : Int) : Int) = (-3771267555337648409979547785072654564279889880833990433949355170285954083479380614968239713716435555289149163164422775 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G021082E2AtanDown ^ 2)) * q11EdgeS003G021082E2AtanH1) = N3.frac (-3771267555337648409979547785072654564279889880833990433949355170285954083479380614968239713716435555289149163164422775) (((693 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 390 : Nat) : Int) + (-3771267555337648409979547785072654564279889880833990433949355170285954083479380614968239713716435555289149163164422775 : Int) * 1) * (((693 * 2 ^ 390 : Nat) : Int) : Int) = (1743786511267150293613020438736496904918616706242849500182893353894820297925964904422477297222939342945766415462923480457 : Int) * 1 * ((693 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G021082E2AtanDown ^ 2)) * q11EdgeS003G021082E2AtanH1)) = N3.frac (1743786511267150293613020438736496904918616706242849500182893353894820297925964904422477297222939342945766415462923480457) (((693 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1743786511267150293613020438736496904918616706242849500182893353894820297925964904422477297222939342945766415462923480457 : Int) * ((693 * 2 ^ 390 : Nat) : Int) = (1743786511267150293613020438736496904918616706242849500182893353894820297925964904422477297222939342945766415462923480457 : Int) * ((693 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G021082E2AtanDown ^ 2)) * q11EdgeS003G021082E2AtanH1)) = q11EdgeS003G021082E2AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G021082E2AtanDown ^ 2) 0 5 q11EdgeS003G021082E2AtanH1 q11EdgeS003G021082E2AtanH0 q11EdgeS003G021082E2AtanH1_exact hBridge33
theorem q11EdgeS003G021082E2AtanP0_exact : (q11EdgeS003G021082E2AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G021082E2AtanP0 := by
  have hBridge1 : q11EdgeS003G021082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G021082E2AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_0ca56b6b75ec9a5e : q11EdgeS003G021082E2AtanP1 = N3.frac (1964290604906048058025) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS003G021082E2AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G021082E2AtanP1_exact : (q11EdgeS003G021082E2AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G021082E2AtanP1 := by
  have hBridge1 : q11EdgeS003G021082E2AtanP1 = N3.frac (1964290604906048058025) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_0ca56b6b75ec9a5e
  have hBridge2 : q11EdgeS003G021082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G021082E2AtanDown = N3.frac (44320318195) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (44320318195 : Int) * (44320318195 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1964290604906048058025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G021082E2AtanDown * q11EdgeS003G021082E2AtanDown) = N3.frac (1964290604906048058025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G021082E2AtanDown ^ 2) = (q11EdgeS003G021082E2AtanDown * q11EdgeS003G021082E2AtanDown) := pow_two q11EdgeS003G021082E2AtanDown
  have hBridge10 : (q11EdgeS003G021082E2AtanDown ^ 2) = N3.frac (1964290604906048058025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1964290604906048058025 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1964290604906048058025 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G021082E2AtanP0 * (q11EdgeS003G021082E2AtanDown ^ 2)) = N3.frac (1964290604906048058025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1964290604906048058025 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (1964290604906048058025 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G021082E2AtanP0 * (q11EdgeS003G021082E2AtanDown ^ 2)) = q11EdgeS003G021082E2AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G021082E2AtanDown ^ 2) 0 q11EdgeS003G021082E2AtanP0 q11EdgeS003G021082E2AtanP1 q11EdgeS003G021082E2AtanP0_exact hBridge19
private theorem root158SharedFracBridge_66ccdccfdf62d785 : q11EdgeS003G021082E2AtanP2 = N3.frac (3858437580522168191122831677650873766900625) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS003G021082E2AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G021082E2AtanP2_exact : (q11EdgeS003G021082E2AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G021082E2AtanP2 := by
  have hBridge1 : q11EdgeS003G021082E2AtanP2 = N3.frac (3858437580522168191122831677650873766900625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_66ccdccfdf62d785
  have hBridge2 : q11EdgeS003G021082E2AtanP1 = N3.frac (1964290604906048058025) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_0ca56b6b75ec9a5e
  have hBridge3 : q11EdgeS003G021082E2AtanDown = N3.frac (44320318195) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (44320318195 : Int) * (44320318195 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1964290604906048058025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G021082E2AtanDown * q11EdgeS003G021082E2AtanDown) = N3.frac (1964290604906048058025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G021082E2AtanDown ^ 2) = (q11EdgeS003G021082E2AtanDown * q11EdgeS003G021082E2AtanDown) := pow_two q11EdgeS003G021082E2AtanDown
  have hBridge10 : (q11EdgeS003G021082E2AtanDown ^ 2) = N3.frac (1964290604906048058025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1964290604906048058025 : Int) * (1964290604906048058025 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (3858437580522168191122831677650873766900625 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G021082E2AtanP1 * (q11EdgeS003G021082E2AtanDown ^ 2)) = N3.frac (3858437580522168191122831677650873766900625) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3858437580522168191122831677650873766900625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (3858437580522168191122831677650873766900625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G021082E2AtanP1 * (q11EdgeS003G021082E2AtanDown ^ 2)) = q11EdgeS003G021082E2AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G021082E2AtanDown ^ 2) 1 q11EdgeS003G021082E2AtanP1 q11EdgeS003G021082E2AtanP2 q11EdgeS003G021082E2AtanP1_exact hBridge19
private theorem root158SharedFracBridge_a81b1450636406e0 : q11EdgeS003G021082E2AtanP3 = N3.frac (7579092689036118268373044529312436818487510859672227804408765625) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS003G021082E2AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G021082E2AtanP3_exact : (q11EdgeS003G021082E2AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G021082E2AtanP3 := by
  have hBridge1 : q11EdgeS003G021082E2AtanP3 = N3.frac (7579092689036118268373044529312436818487510859672227804408765625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_a81b1450636406e0
  have hBridge2 : q11EdgeS003G021082E2AtanP2 = N3.frac (3858437580522168191122831677650873766900625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_66ccdccfdf62d785
  have hBridge3 : q11EdgeS003G021082E2AtanDown = N3.frac (44320318195) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (44320318195 : Int) * (44320318195 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1964290604906048058025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G021082E2AtanDown * q11EdgeS003G021082E2AtanDown) = N3.frac (1964290604906048058025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G021082E2AtanDown ^ 2) = (q11EdgeS003G021082E2AtanDown * q11EdgeS003G021082E2AtanDown) := pow_two q11EdgeS003G021082E2AtanDown
  have hBridge10 : (q11EdgeS003G021082E2AtanDown ^ 2) = N3.frac (1964290604906048058025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3858437580522168191122831677650873766900625 : Int) * (1964290604906048058025 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (7579092689036118268373044529312436818487510859672227804408765625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G021082E2AtanP2 * (q11EdgeS003G021082E2AtanDown ^ 2)) = N3.frac (7579092689036118268373044529312436818487510859672227804408765625) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7579092689036118268373044529312436818487510859672227804408765625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (7579092689036118268373044529312436818487510859672227804408765625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G021082E2AtanP2 * (q11EdgeS003G021082E2AtanDown ^ 2)) = q11EdgeS003G021082E2AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G021082E2AtanDown ^ 2) 2 q11EdgeS003G021082E2AtanP2 q11EdgeS003G021082E2AtanP3 q11EdgeS003G021082E2AtanP2_exact hBridge19
private theorem root158SharedFracBridge_188b8217f953e3a8 : q11EdgeS003G021082E2AtanP4 = N3.frac (14887540562785763143690571901945644994939054640873238228069808382635659127818625390625) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS003G021082E2AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G021082E2AtanP4_exact : (q11EdgeS003G021082E2AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G021082E2AtanP4 := by
  have hBridge1 : q11EdgeS003G021082E2AtanP4 = N3.frac (14887540562785763143690571901945644994939054640873238228069808382635659127818625390625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_188b8217f953e3a8
  have hBridge2 : q11EdgeS003G021082E2AtanP3 = N3.frac (7579092689036118268373044529312436818487510859672227804408765625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_a81b1450636406e0
  have hBridge3 : q11EdgeS003G021082E2AtanDown = N3.frac (44320318195) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (44320318195 : Int) * (44320318195 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1964290604906048058025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G021082E2AtanDown * q11EdgeS003G021082E2AtanDown) = N3.frac (1964290604906048058025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G021082E2AtanDown ^ 2) = (q11EdgeS003G021082E2AtanDown * q11EdgeS003G021082E2AtanDown) := pow_two q11EdgeS003G021082E2AtanDown
  have hBridge10 : (q11EdgeS003G021082E2AtanDown ^ 2) = N3.frac (1964290604906048058025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7579092689036118268373044529312436818487510859672227804408765625 : Int) * (1964290604906048058025 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (14887540562785763143690571901945644994939054640873238228069808382635659127818625390625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G021082E2AtanP3 * (q11EdgeS003G021082E2AtanDown ^ 2)) = N3.frac (14887540562785763143690571901945644994939054640873238228069808382635659127818625390625) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (14887540562785763143690571901945644994939054640873238228069808382635659127818625390625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (14887540562785763143690571901945644994939054640873238228069808382635659127818625390625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G021082E2AtanP3 * (q11EdgeS003G021082E2AtanDown ^ 2)) = q11EdgeS003G021082E2AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G021082E2AtanDown ^ 2) 3 q11EdgeS003G021082E2AtanP3 q11EdgeS003G021082E2AtanP4 q11EdgeS003G021082E2AtanP3_exact hBridge19
private theorem root158SharedFracBridge_6381ea3cd86477ff : q11EdgeS003G021082E2AtanP5 = N3.frac (29243456057637773823801348550836701485537894950480487617043694948827503909341865954876447977100738291015625) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS003G021082E2AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G021082E2AtanP5_exact : (q11EdgeS003G021082E2AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G021082E2AtanP5 := by
  have hBridge1 : q11EdgeS003G021082E2AtanP5 = N3.frac (29243456057637773823801348550836701485537894950480487617043694948827503909341865954876447977100738291015625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_6381ea3cd86477ff
  have hBridge2 : q11EdgeS003G021082E2AtanP4 = N3.frac (14887540562785763143690571901945644994939054640873238228069808382635659127818625390625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_188b8217f953e3a8
  have hBridge3 : q11EdgeS003G021082E2AtanDown = N3.frac (44320318195) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (44320318195 : Int) * (44320318195 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1964290604906048058025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G021082E2AtanDown * q11EdgeS003G021082E2AtanDown) = N3.frac (1964290604906048058025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G021082E2AtanDown ^ 2) = (q11EdgeS003G021082E2AtanDown * q11EdgeS003G021082E2AtanDown) := pow_two q11EdgeS003G021082E2AtanDown
  have hBridge10 : (q11EdgeS003G021082E2AtanDown ^ 2) = N3.frac (1964290604906048058025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (14887540562785763143690571901945644994939054640873238228069808382635659127818625390625 : Int) * (1964290604906048058025 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (29243456057637773823801348550836701485537894950480487617043694948827503909341865954876447977100738291015625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G021082E2AtanP4 * (q11EdgeS003G021082E2AtanDown ^ 2)) = N3.frac (29243456057637773823801348550836701485537894950480487617043694948827503909341865954876447977100738291015625) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (29243456057637773823801348550836701485537894950480487617043694948827503909341865954876447977100738291015625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (29243456057637773823801348550836701485537894950480487617043694948827503909341865954876447977100738291015625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G021082E2AtanP4 * (q11EdgeS003G021082E2AtanDown ^ 2)) = q11EdgeS003G021082E2AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G021082E2AtanDown ^ 2) 4 q11EdgeS003G021082E2AtanP4 q11EdgeS003G021082E2AtanP5 q11EdgeS003G021082E2AtanP4_exact hBridge19
private theorem root158SharedFracBridge_564df350cfd800a1 : q11EdgeS003G021082E2AtanP6 = N3.frac (57442645989000738128532267962876939444256670307036109453926579591501626445849156786758588046559455354967073403055964336181640625) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS003G021082E2AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G021082E2AtanP6_exact : (q11EdgeS003G021082E2AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G021082E2AtanP6 := by
  have hBridge1 : q11EdgeS003G021082E2AtanP6 = N3.frac (57442645989000738128532267962876939444256670307036109453926579591501626445849156786758588046559455354967073403055964336181640625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_564df350cfd800a1
  have hBridge2 : q11EdgeS003G021082E2AtanP5 = N3.frac (29243456057637773823801348550836701485537894950480487617043694948827503909341865954876447977100738291015625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_6381ea3cd86477ff
  have hBridge3 : q11EdgeS003G021082E2AtanDown = N3.frac (44320318195) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (44320318195 : Int) * (44320318195 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1964290604906048058025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G021082E2AtanDown * q11EdgeS003G021082E2AtanDown) = N3.frac (1964290604906048058025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G021082E2AtanDown ^ 2) = (q11EdgeS003G021082E2AtanDown * q11EdgeS003G021082E2AtanDown) := pow_two q11EdgeS003G021082E2AtanDown
  have hBridge10 : (q11EdgeS003G021082E2AtanDown ^ 2) = N3.frac (1964290604906048058025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (29243456057637773823801348550836701485537894950480487617043694948827503909341865954876447977100738291015625 : Int) * (1964290604906048058025 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (57442645989000738128532267962876939444256670307036109453926579591501626445849156786758588046559455354967073403055964336181640625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G021082E2AtanP5 * (q11EdgeS003G021082E2AtanDown ^ 2)) = N3.frac (57442645989000738128532267962876939444256670307036109453926579591501626445849156786758588046559455354967073403055964336181640625) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (57442645989000738128532267962876939444256670307036109453926579591501626445849156786758588046559455354967073403055964336181640625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (57442645989000738128532267962876939444256670307036109453926579591501626445849156786758588046559455354967073403055964336181640625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G021082E2AtanP5 * (q11EdgeS003G021082E2AtanDown ^ 2)) = q11EdgeS003G021082E2AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G021082E2AtanDown ^ 2) 5 q11EdgeS003G021082E2AtanP5 q11EdgeS003G021082E2AtanP6 q11EdgeS003G021082E2AtanP5_exact hBridge19
def q11EdgeS003G021082E2AtanSeries : QI := ⟨((303654133788466774950092571423706765525250703560958430692738210091634539817520634798095770754731804711860217552454360789561171587668989692507483283360903905 : Rat) / (9009 * 2 ^ 507)), ((303654133791903388579852377809819521102115161966434675727543168927358634059802471465423011788419352328669579361662533627251299786962944537556069892531359007 : Rat) / (9009 * 2 ^ 507))⟩
def q11EdgeS003G021082E2AtanShifted : QI := ⟨((1303047495473990687540979576846441844331354201903368121880220792391666678025552266608126827299989567429791251171464831346226860998538243724272438131364610896491162829774677 : Rat) / (4295825958251953125 * 2 ^ 507)), ((1303047495475629392619836294581918055577155130081560443968644466042600299665950326965711796779206710912534569005705732276782675494039294194649886931924062922271951202885803 : Rat) / (4295825958251953125 * 2 ^ 507))⟩
def q11EdgeS003G021082E2AtanPositive : QI := ⟨((1524268541934099236527254602374307341997238523962864184679766462506303161538236886487487171445877194298241410730360319286966008033760033857975085233434206626493297787854677 : Rat) / (4295825958251953125 * 2 ^ 507)), ((1524268541935737941615110946570518520927044831162882630047706654770762775210023793260836932603503063691917156623000899951339064392452365053365363094119965264217883983552683 : Rat) / (4295825958251953125 * 2 ^ 507))⟩
def q11EdgeS003G021082E2AtanValue : QI := ⟨((232780631649 : Rat) / 274877906944), ((465561263299 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_31514bedb9c1d75c : q11EdgeS003G021082E2AtanSeries.lo = N3.frac (303654133788466774950092571423706765525250703560958430692738210091634539817520634798095770754731804711860217552454360789561171587668989692507483283360903905) (((9009 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G021082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_2163660f8296ea69 : q11EdgeS003G021082E2AtanSeries.hi = N3.frac (303654133791903388579852377809819521102115161966434675727543168927358634059802471465423011788419352328669579361662533627251299786962944537556069892531359007) (((9009 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G021082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G021082E2AtanSeries_exact : atser q11EdgeS003G021082E2AtanRatio = q11EdgeS003G021082E2AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G021082E2AtanRatio q11EdgeS003G021082E2AtanDown q11EdgeS003G021082E2AtanUp q11EdgeS003G021082E2AtanH0 q11EdgeS003G021082E2AtanP6 q11EdgeS003G021082E2AtanSeries
    q11EdgeS003G021082E2AtanDown_exact q11EdgeS003G021082E2AtanUp_exact q11EdgeS003G021082E2AtanH0_exact q11EdgeS003G021082E2AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G021082E2AtanDown = N3.frac (44320318195) (549755813888) := rfl
  have hBridge5 : q11EdgeS003G021082E2AtanUp = N3.frac (88640636391) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G021082E2AtanH0 = N3.frac (1743786511267150293613020438736496904918616706242849500182893353894820297925964904422477297222939342945766415462923480457) (((693 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_12661a134bd53a11
  have hBridge7 : q11EdgeS003G021082E2AtanP6 = N3.frac (57442645989000738128532267962876939444256670307036109453926579591501626445849156786758588046559455354967073403055964336181640625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_564df350cfd800a1
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (44320318195 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 44320318195 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS003G021082E2AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (44320318195 : Int) * (1743786511267150293613020438736496904918616706242849500182893353894820297925964904422477297222939342945766415462923480457 : Int) * (((693 * 2 ^ 429 : Nat) : Int) : Int) = (77285173043509053663816742039840046585625752999925932791602544140369178166423463116406956523084261532540596161461336878791104015115 : Int) * 549755813888 * ((693 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G021082E2AtanDown * q11EdgeS003G021082E2AtanH0) = N3.frac (77285173043509053663816742039840046585625752999925932791602544140369178166423463116406956523084261532540596161461336878791104015115) (((693 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (44320318195 : Int) * (57442645989000738128532267962876939444256670307036109453926579591501626445849156786758588046559455354967073403055964336181640625 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (2545876348195253183946418924439710403797202093259048718352873699663345201940061565761584384872438536318037366971361824772142263817138671875 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS003G021082E2AtanDown * q11EdgeS003G021082E2AtanP6) = N3.frac (2545876348195253183946418924439710403797202093259048718352873699663345201940061565761584384872438536318037366971361824772142263817138671875) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (2545876348195253183946418924439710403797202093259048718352873699663345201940061565761584384872438536318037366971361824772142263817138671875 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (2545876348195253183946418924439710403797202093259048718352873699663345201940061565761584384872438536318037366971361824772142263817138671875 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS003G021082E2AtanDown * q11EdgeS003G021082E2AtanP6) / (13 : Rat)) = N3.frac (2545876348195253183946418924439710403797202093259048718352873699663345201940061565761584384872438536318037366971361824772142263817138671875) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((693 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : ((77285173043509053663816742039840046585625752999925932791602544140369178166423463116406956523084261532540596161461336878791104015115 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (2545876348195253183946418924439710403797202093259048718352873699663345201940061565761584384872438536318037366971361824772142263817138671875 : Int) * ((693 * 2 ^ 429 : Nat) : Int)) * (((9009 * 2 ^ 507 : Nat) : Int) : Int) = (303654133788466774950092571423706765525250703560958430692738210091634539817520634798095770754731804711860217552454360789561171587668989692507483283360903905 : Int) * ((693 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS003G021082E2AtanDown * q11EdgeS003G021082E2AtanH0) - ((q11EdgeS003G021082E2AtanDown * q11EdgeS003G021082E2AtanP6) / (13 : Rat))) = N3.frac (303654133788466774950092571423706765525250703560958430692738210091634539817520634798095770754731804711860217552454360789561171587668989692507483283360903905) (((9009 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((693 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt37 : ((77285173043509053663816742039840046585625752999925932791602544140369178166423463116406956523084261532540596161461336878791104015115 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (2545876348195253183946418924439710403797202093259048718352873699663345201940061565761584384872438536318037366971361824772142263817138671875 : Int) * ((693 * 2 ^ 429 : Nat) : Int)) * (((9009 * 2 ^ 507 : Nat) : Int) : Int) = (303654133788470303534711170044619715261879976999578093614839467133158176900468368194545659680061950267817650752265697589351793895158123881685133837560122655 : Int) * ((693 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS003G021082E2AtanDown * q11EdgeS003G021082E2AtanH0) + ((q11EdgeS003G021082E2AtanDown * q11EdgeS003G021082E2AtanP6) / (13 : Rat))) = N3.frac (303654133788470303534711170044619715261879976999578093614839467133158176900468368194545659680061950267817650752265697589351793895158123881685133837560122655) (((9009 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((88640636391 : Int) * 549755813888 - (44320318195 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS003G021082E2AtanUp - q11EdgeS003G021082E2AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt47 : ((303654133788470303534711170044619715261879976999578093614839467133158176900468368194545659680061950267817650752265697589351793895158123881685133837560122655 : Int) * 1099511627776 + (1 : Int) * ((9009 * 2 ^ 507 : Nat) : Int)) * (((9009 * 2 ^ 507 : Nat) : Int) : Int) = (303654133791903388579852377809819521102115161966434675727543168927358634059802471465423011788419352328669579361662533627251299786962944537556069892531359007 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS003G021082E2AtanDown * q11EdgeS003G021082E2AtanH0) + ((q11EdgeS003G021082E2AtanDown * q11EdgeS003G021082E2AtanP6) / (13 : Rat))) + (q11EdgeS003G021082E2AtanUp - q11EdgeS003G021082E2AtanDown)) = N3.frac (303654133791903388579852377809819521102115161966434675727543168927358634059802471465423011788419352328669579361662533627251299786962944537556069892531359007) (((9009 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS003G021082E2AtanSeries.lo = N3.frac (303654133788466774950092571423706765525250703560958430692738210091634539817520634798095770754731804711860217552454360789561171587668989692507483283360903905) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_31514bedb9c1d75c
  have hBridge52 : q11EdgeS003G021082E2AtanSeries.hi = N3.frac (303654133791903388579852377809819521102115161966434675727543168927358634059802471465423011788419352328669579361662533627251299786962944537556069892531359007) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2163660f8296ea69
  have hInt53 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt54 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt55 : (303654133788466774950092571423706765525250703560958430692738210091634539817520634798095770754731804711860217552454360789561171587668989692507483283360903905 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) = (303654133788466774950092571423706765525250703560958430692738210091634539817520634798095770754731804711860217552454360789561171587668989692507483283360903905 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS003G021082E2AtanDown * q11EdgeS003G021082E2AtanH0) - ((q11EdgeS003G021082E2AtanDown * q11EdgeS003G021082E2AtanP6) / (13 : Rat))) = q11EdgeS003G021082E2AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt58 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt59 : (303654133791903388579852377809819521102115161966434675727543168927358634059802471465423011788419352328669579361662533627251299786962944537556069892531359007 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) = (303654133791903388579852377809819521102115161966434675727543168927358634059802471465423011788419352328669579361662533627251299786962944537556069892531359007 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS003G021082E2AtanDown * q11EdgeS003G021082E2AtanH0) + ((q11EdgeS003G021082E2AtanDown * q11EdgeS003G021082E2AtanP6) / (13 : Rat))) + (q11EdgeS003G021082E2AtanUp - q11EdgeS003G021082E2AtanDown)) = q11EdgeS003G021082E2AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_f269b69c3197cd66 : q11EdgeS003G021082E2AtanShifted.lo = N3.frac (1303047495473990687540979576846441844331354201903368121880220792391666678025552266608126827299989567429791251171464831346226860998538243724272438131364610896491162829774677) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G021082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_cf4a3fa346b60bc3 : q11EdgeS003G021082E2AtanShifted.hi = N3.frac (1303047495475629392619836294581918055577155130081560443968644466042600299665950326965711796779206710912534569005705732276782675494039294194649886931924062922271951202885803) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G021082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G021082E2AtanShifted_exact : atanS q11EdgeS003G021082E2AtanReduced = q11EdgeS003G021082E2AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G021082E2AtanReduced q11EdgeS003G021082E2AtanRatio q11EdgeS003G021082E2AtanIndex q11EdgeS003G021082E2AtanSeries q11EdgeS003G021082E2AtanShifted
    q11EdgeS003G021082E2AtanIndex_exact q11EdgeS003G021082E2AtanRatio_exact q11EdgeS003G021082E2AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 3).lo = N3.frac (643501108793284386802) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 3).hi = N3.frac (643501108793284386803) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G021082E2AtanSeries.lo = N3.frac (303654133788466774950092571423706765525250703560958430692738210091634539817520634798095770754731804711860217552454360789561171587668989692507483283360903905) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_31514bedb9c1d75c
  have hBridge9 : q11EdgeS003G021082E2AtanSeries.hi = N3.frac (303654133791903388579852377809819521102115161966434675727543168927358634059802471465423011788419352328669579361662533627251299786962944537556069892531359007) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2163660f8296ea69
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt12 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((643501108793284386802 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) + (303654133788466774950092571423706765525250703560958430692738210091634539817520634798095770754731804711860217552454360789561171587668989692507483283360903905 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (1303047495473990687540979576846441844331354201903368121880220792391666678025552266608126827299989567429791251171464831346226860998538243724272438131364610896491162829774677 : Int) * 1000000000000000000000 * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 3).lo + q11EdgeS003G021082E2AtanSeries.lo) = N3.frac (1303047495473990687540979576846441844331354201903368121880220792391666678025552266608126827299989567429791251171464831346226860998538243724272438131364610896491162829774677) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt17 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((643501108793284386803 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) + (303654133791903388579852377809819521102115161966434675727543168927358634059802471465423011788419352328669579361662533627251299786962944537556069892531359007 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (1303047495475629392619836294581918055577155130081560443968644466042600299665950326965711796779206710912534569005705732276782675494039294194649886931924062922271951202885803 : Int) * 1000000000000000000000 * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 3).hi + q11EdgeS003G021082E2AtanSeries.hi) = N3.frac (1303047495475629392619836294581918055577155130081560443968644466042600299665950326965711796779206710912534569005705732276782675494039294194649886931924062922271951202885803) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G021082E2AtanShifted.lo = N3.frac (1303047495473990687540979576846441844331354201903368121880220792391666678025552266608126827299989567429791251171464831346226860998538243724272438131364610896491162829774677) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f269b69c3197cd66
  have hBridge21 : q11EdgeS003G021082E2AtanShifted.hi = N3.frac (1303047495475629392619836294581918055577155130081560443968644466042600299665950326965711796779206710912534569005705732276782675494039294194649886931924062922271951202885803) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_cf4a3fa346b60bc3
  have hInt22 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (1303047495473990687540979576846441844331354201903368121880220792391666678025552266608126827299989567429791251171464831346226860998538243724272438131364610896491162829774677 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (1303047495473990687540979576846441844331354201903368121880220792391666678025552266608126827299989567429791251171464831346226860998538243724272438131364610896491162829774677 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 3).lo + q11EdgeS003G021082E2AtanSeries.lo) = q11EdgeS003G021082E2AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (1303047495475629392619836294581918055577155130081560443968644466042600299665950326965711796779206710912534569005705732276782675494039294194649886931924062922271951202885803 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (1303047495475629392619836294581918055577155130081560443968644466042600299665950326965711796779206710912534569005705732276782675494039294194649886931924062922271951202885803 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 3).hi + q11EdgeS003G021082E2AtanSeries.hi) = q11EdgeS003G021082E2AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G021082E2AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_8e03eccaf91dfe29 : q11EdgeS003G021082E2AtanPositive.lo = N3.frac (1524268541934099236527254602374307341997238523962864184679766462506303161538236886487487171445877194298241410730360319286966008033760033857975085233434206626493297787854677) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G021082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_6bfe94320d27e2e5 : q11EdgeS003G021082E2AtanPositive.hi = N3.frac (1524268541935737941615110946570518520927044831162882630047706654770762775210023793260836932603503063691917156623000899951339064392452365053365363094119965264217883983552683) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G021082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G021082E2AtanPositive_exact : atanP q11EdgeS003G021082E2AtanMagnitude = q11EdgeS003G021082E2AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G021082E2AtanMagnitude q11EdgeS003G021082E2AtanReduced q11EdgeS003G021082E2AtanShifted q11EdgeS003G021082E2AtanPositive
    q11EdgeS003G021082E2AtanReduced_exact q11EdgeS003G021082E2AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G021082E2AtanMagnitude = N3.frac (1819754225132225831921) (1608794535850000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1608794535850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1608794535849999999999 rfl
  have hInt7 : (1 : Int) * 1608794535850000000000 < (1819754225132225831921 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 210959689282225831920 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G021082E2AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G021082E2AtanShifted.lo = N3.frac (1303047495473990687540979576846441844331354201903368121880220792391666678025552266608126827299989567429791251171464831346226860998538243724272438131364610896491162829774677) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f269b69c3197cd66
  have hBridge24 : q11EdgeS003G021082E2AtanShifted.hi = N3.frac (1303047495475629392619836294581918055577155130081560443968644466042600299665950326965711796779206710912534569005705732276782675494039294194649886931924062922271951202885803) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_cf4a3fa346b60bc3
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) - (1303047495475629392619836294581918055577155130081560443968644466042600299665950326965711796779206710912534569005705732276782675494039294194649886931924062922271951202885803 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (1524268541934099236527254602374307341997238523962864184679766462506303161538236886487487171445877194298241410730360319286966008033760033857975085233434206626493297787854677 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G021082E2AtanShifted.hi) = N3.frac (1524268541934099236527254602374307341997238523962864184679766462506303161538236886487487171445877194298241410730360319286966008033760033857975085233434206626493297787854677) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) - (1303047495473990687540979576846441844331354201903368121880220792391666678025552266608126827299989567429791251171464831346226860998538243724272438131364610896491162829774677 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (1524268541935737941615110946570518520927044831162882630047706654770762775210023793260836932603503063691917156623000899951339064392452365053365363094119965264217883983552683 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G021082E2AtanShifted.lo) = N3.frac (1524268541935737941615110946570518520927044831162882630047706654770762775210023793260836932603503063691917156623000899951339064392452365053365363094119965264217883983552683) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G021082E2AtanPositive.lo = N3.frac (1524268541934099236527254602374307341997238523962864184679766462506303161538236886487487171445877194298241410730360319286966008033760033857975085233434206626493297787854677) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_8e03eccaf91dfe29
  have hBridge46 : q11EdgeS003G021082E2AtanPositive.hi = N3.frac (1524268541935737941615110946570518520927044831162882630047706654770762775210023793260836932603503063691917156623000899951339064392452365053365363094119965264217883983552683) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_6bfe94320d27e2e5
  have hInt47 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (1524268541934099236527254602374307341997238523962864184679766462506303161538236886487487171445877194298241410730360319286966008033760033857975085233434206626493297787854677 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (1524268541934099236527254602374307341997238523962864184679766462506303161538236886487487171445877194298241410730360319286966008033760033857975085233434206626493297787854677 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G021082E2AtanShifted.hi) = q11EdgeS003G021082E2AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (1524268541935737941615110946570518520927044831162882630047706654770762775210023793260836932603503063691917156623000899951339064392452365053365363094119965264217883983552683 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (1524268541935737941615110946570518520927044831162882630047706654770762775210023793260836932603503063691917156623000899951339064392452365053365363094119965264217883983552683 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G021082E2AtanShifted.lo) = q11EdgeS003G021082E2AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G021082E2AtanValue_exact : atanI q11EdgeS003G021082E2AtanArgument = q11EdgeS003G021082E2AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G021082E2AtanArgument q11EdgeS003G021082E2AtanMagnitude q11EdgeS003G021082E2AtanPositive q11EdgeS003G021082E2AtanValue
    q11EdgeS003G021082E2AtanMagnitude_exact q11EdgeS003G021082E2AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G021082E2AtanArgument = N3.frac (1819754225132225831921) (1608794535850000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1608794535850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1608794535849999999999 rfl
  have hInt7 : (0 : Int) * 1608794535850000000000 ≤ (1819754225132225831921 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1819754225132225831921 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G021082E2AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G021082E2AtanPositive.lo = N3.frac (1524268541934099236527254602374307341997238523962864184679766462506303161538236886487487171445877194298241410730360319286966008033760033857975085233434206626493297787854677) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_8e03eccaf91dfe29
  have hBridge10 : q11EdgeS003G021082E2AtanPositive.hi = N3.frac (1524268541935737941615110946570518520927044831162882630047706654770762775210023793260836932603503063691917156623000899951339064392452365053365363094119965264217883983552683) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_6bfe94320d27e2e5
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (931122526596 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) ≤ (1524268541934099236527254602374307341997238523962864184679766462506303161538236886487487171445877194298241410730360319286966008033760033857975085233434206626493297787854677 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1759507462900734833491312476052787430507469755632061765696359151136240934812344539151934557229842053811491619999065357848465709177151300485773002362675497478395831204708352 rfl
  have hInt13 : (1524268541934099236527254602374307341997238523962864184679766462506303161538236886487487171445877194298241410730360319286966008033760033857975085233434206626493297787854677 : Int) * 1099511627776 < ((931122526596 : Int)+1) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 40417829246258703309763328312437225395833967073136640581410132016717400869400643034551054450093892951956752639190787154100102848110021902986562154700502521604168795291647 rfl
  have hBridge14 : (rdn q11EdgeS003G021082E2AtanPositive.lo) = N3.frac (931122526596) 1099511627776 := root129_rdn_cert (931122526596 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((931122526598 : Int)-1) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) < (1524268541935737941615110946570518520927044831162882630047706654770762775210023793260836932603503063691917156623000899951339064392452365053365363094119965264217883983552683 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1761357469347483394314920348646889248487955716655711400328983169261808672100355143567486718197503633396234232559459940307892296563558296304546873231311546286329696782123007 rfl
  have hInt17 : (1524268541935737941615110946570518520927044831162882630047706654770762775210023793260836932603503063691917156623000899951339064392452365053365363094119965264217883983552683 : Int) * 1099511627776 ≤ (931122526598 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 38567822799510142486155455718335407415348006049487005948786113891149663581390038618998893482432313367214140078796204694673515461703026084212691286064453713670303217876992 rfl
  have hBridge18 : (rup q11EdgeS003G021082E2AtanPositive.hi) = N3.frac (931122526598) 1099511627776 := root129_rup_cert (931122526598 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G021082E2AtanValue.lo = N3.frac (232780631649) (274877906944) := rfl
  have hBridge20 : q11EdgeS003G021082E2AtanValue.hi = N3.frac (465561263299) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (931122526596 : Int) * 274877906944 = (232780631649 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G021082E2AtanPositive.lo) = q11EdgeS003G021082E2AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (931122526598 : Int) * 549755813888 = (465561263299 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G021082E2AtanPositive.hi) = q11EdgeS003G021082E2AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G021082E2 : EV := ⟨⟨((-389617965803 : Rat) / 1099511627776), ((-389617965801 : Rat) / 1099511627776)⟩, ⟨((-1630651893589 : Rat) / 2199023255552), ((-815325946793 : Rat) / 1099511627776)⟩, ⟨((232780631649 : Rat) / 274877906944), ((465561263299 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS003G021082E2AtU_exact : edge q11EdgeS003G021082E2U q11EdgeS003G021082Y = q11EdgeS003G021082E2 := by
  refine q11Edge082_exact q11EdgeS003G021082E2U q11EdgeS003G021082Y q11EdgeS003G021082E2LogArgument q11EdgeS003G021082E2AtanArgument q11EdgeS003G021082E2LogValue q11EdgeS003G021082E2AtanValue q11EdgeS003G021082E2
    q11EdgeS003G021082E2LogArgument_exact q11EdgeS003G021082E2AtanArgument_exact q11EdgeS003G021082E2LogValue_exact q11EdgeS003G021082E2AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G021082E2U = N3.frac (1819754225132225831921) (5098709782749406645000) := rfl
  have hBridge5 : q11EdgeS003G021082Y = N3.frac (321758907170000000) (1019741956549881329) := rfl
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
  have hInt17 : 0 < (5098709782749406645000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5098709782749406644999 rfl
  have hInt18 : (0 : Int) * 5098709782749406645000 ≤ (1819754225132225831921 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1819754225132225831921 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G021082E2U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1019741956549881329 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1019741956549881328 rfl
  have hInt22 : (0 : Int) * 1019741956549881329 ≤ (321758907170000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 321758907170000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G021082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G021082E2LogValue.lo = N3.frac (-1630651893589) (1099511627776) := rfl
  have hBridge25 : q11EdgeS003G021082E2LogValue.hi = N3.frac (-815325946793) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (-1630651893589 : Int) * (2199023255552 : Int) = (-1630651893589 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G021082E2LogValue.lo) = N3.frac (-1630651893589) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (-815325946793 : Int) * (1099511627776 : Int) = (-815325946793 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G021082E2LogValue.hi) = N3.frac (-815325946793) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G021082E2AtanValue.lo = N3.frac (232780631649) (274877906944) := rfl
  have hBridge37 : q11EdgeS003G021082E2AtanValue.hi = N3.frac (465561263299) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((-1630651893589 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-3829675149141 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G021082E2LogValue.lo) - (1 : Rat)) = N3.frac (-3829675149141) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5098709782749406645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (11212181385576430849884201943040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1819754225132225831921 : Int) * (-3829675149141 : Int) * (11212181385576430849884201943040000 : Int) = (-6969067533533221853307348473529861 : Int) * 5098709782749406645000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS003G021082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G021082E2LogValue.lo) - (1 : Rat))) = N3.frac (-6969067533533221853307348473529861) (11212181385576430849884201943040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1019741956549881329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2189879176870396650368008192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (321758907170000000 : Int) * (232780631649 : Int) * (2189879176870396650368008192 : Int) = (585150325388473086119765625 : Int) * 1019741956549881329 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS003G021082Y * q11EdgeS003G021082E2AtanValue.lo) = N3.frac (585150325388473086119765625) (2189879176870396650368008192) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (11212181385576430849884201943040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2189879176870396650368008192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (11212181385576430849884201943040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-6969067533533221853307348473529861 : Int) * 2189879176870396650368008192 + (585150325388473086119765625 : Int) * 11212181385576430849884201943040000) * (11212181385576430849884201943040000 : Int) = (-3973097867544239652374148473529861 : Int) * 11212181385576430849884201943040000 * 2189879176870396650368008192 := rfl
  have hBridge57 : ((q11EdgeS003G021082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G021082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS003G021082Y * q11EdgeS003G021082E2AtanValue.lo)) = N3.frac (-3973097867544239652374148473529861) (11212181385576430849884201943040000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((-815325946793 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-1914837574569 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G021082E2LogValue.hi) - (1 : Rat)) = N3.frac (-1914837574569) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5098709782749406645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (5606090692788215424942100971520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (1819754225132225831921 : Int) * (-1914837574569 : Int) * (5606090692788215424942100971520000 : Int) = (-3484533766763881295315975898017049 : Int) * 5098709782749406645000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS003G021082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G021082E2LogValue.hi) - (1 : Rat))) = N3.frac (-3484533766763881295315975898017049) (5606090692788215424942100971520000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1019741956549881329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4379758353740793300736016384 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (321758907170000000 : Int) * (465561263299 : Int) * (4379758353740793300736016384 : Int) = (1170300650779459913701796875 : Int) * 1019741956549881329 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS003G021082Y * q11EdgeS003G021082E2AtanValue.hi) = N3.frac (1170300650779459913701796875) (4379758353740793300736016384) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (5606090692788215424942100971520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4379758353740793300736016384 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (5606090692788215424942100971520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-3484533766763881295315975898017049 : Int) * 4379758353740793300736016384 + (1170300650779459913701796875 : Int) * 5606090692788215424942100971520000) * (5606090692788215424942100971520000 : Int) = (-1986548933766172605777675898017049 : Int) * 5606090692788215424942100971520000 * 4379758353740793300736016384 := rfl
  have hBridge77 : ((q11EdgeS003G021082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G021082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS003G021082Y * q11EdgeS003G021082E2AtanValue.hi)) = N3.frac (-1986548933766172605777675898017049) (5606090692788215424942100971520000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (11212181385576430849884201943040000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-389617965803 : Int) * 11212181385576430849884201943040000 ≤ (-3973097867544239652374148473529861 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5629612438832848040581757208100864 rfl
  have hInt80 : (-3973097867544239652374148473529861 : Int) * 1099511627776 < ((-389617965803 : Int)+1) * 11212181385576430849884201943040000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5582568946743582809302444734939135 rfl
  have hBridge81 : (rdn ((q11EdgeS003G021082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G021082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS003G021082Y * q11EdgeS003G021082E2AtanValue.lo))) = N3.frac (-389617965803) 1099511627776 := root129_rdn_cert (-389617965803 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (5606090692788215424942100971520000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-389617965801 : Int)-1) * 5606090692788215424942100971520000 < (-1986548933766172605777675898017049 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3747753519708425160822219369086975 rfl
  have hInt84 : (-1986548933766172605777675898017049 : Int) * 1099511627776 ≤ (-389617965801 : Int) * 5606090692788215424942100971520000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1858337173079790264119881602433024 rfl
  have hBridge85 : (rup ((q11EdgeS003G021082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G021082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS003G021082Y * q11EdgeS003G021082E2AtanValue.hi))) = N3.frac (-389617965801) 1099511627776 := root129_rup_cert (-389617965801 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G021082E2.g.lo = N3.frac (-389617965803) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-389617965803 : Int) * 1099511627776 = (-389617965803 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G021082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G021082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS003G021082Y * q11EdgeS003G021082E2AtanValue.lo))) = q11EdgeS003G021082E2.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G021082E2.g.hi = N3.frac (-389617965801) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-389617965801 : Int) * 1099511627776 = (-389617965801 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G021082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G021082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS003G021082Y * q11EdgeS003G021082E2AtanValue.hi))) = q11EdgeS003G021082E2.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G021082E2.l.lo = N3.frac (-1630651893589) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (-1630651893589 : Int) * 2199023255552 = (-1630651893589 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G021082E2LogValue.lo) = q11EdgeS003G021082E2.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G021082E2.l.hi = N3.frac (-815325946793) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (-815325946793 : Int) * 1099511627776 = (-815325946793 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G021082E2LogValue.hi) = q11EdgeS003G021082E2.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G021082E2.a.lo = N3.frac (232780631649) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (232780631649 : Int) * 274877906944 = (232780631649 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS003G021082E2AtanValue.lo = q11EdgeS003G021082E2.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G021082E2.a.hi = N3.frac (465561263299) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (465561263299 : Int) * 549755813888 = (465561263299 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS003G021082E2AtanValue.hi = q11EdgeS003G021082E2.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G021082E2_exact : edge (q11EdgeS003G021082X - 2) q11EdgeS003G021082Y = q11EdgeS003G021082E2 := by
  rw [q11EdgeS003G021082E2U_exact]
  exact q11EdgeS003G021082E2AtU_exact

end Li2Lean.P0.Q11Data
end
