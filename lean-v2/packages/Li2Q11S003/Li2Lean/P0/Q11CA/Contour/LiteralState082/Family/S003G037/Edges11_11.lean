/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S003G037.Coordinates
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
def q11EdgeS003G037082F02U : Rat := ((25176680531542607594501 : Rat) / 5274355490485406245000)
def q11EdgeS003G037082F02LogArgument : Rat := ((641058980725629152529209061721672161645439001 : Rat) / 27818825840013550286627689322685000025000000)
def q11EdgeS003G037082F02AtanArgument : Rat := ((25176680531542607594501 : Rat) / 2682114490150000000000)
theorem q11EdgeS003G037082F02U_exact : q11EdgeS003G037082X + frequencyEdge 2 = q11EdgeS003G037082F02U := by
  have hBridge1 : q11EdgeS003G037082X = N3.frac (11990791805329091982001) (5274355490485406245000) := rfl
  have hBridge2 : frequencyEdge 2 = N3.frac (5) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5274355490485406245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5274355490485406245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((11990791805329091982001 : Int) * 2 + (5 : Int) * 5274355490485406245000) * (5274355490485406245000 : Int) = (25176680531542607594501 : Int) * 5274355490485406245000 * 2 := rfl
  have hBridge7 : (q11EdgeS003G037082X + frequencyEdge 2) = N3.frac (25176680531542607594501) (5274355490485406245000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G037082F02U = N3.frac (25176680531542607594501) (5274355490485406245000) := rfl
  have hInt9 : (5274355490485406245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5274355490485406245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (25176680531542607594501 : Int) * 5274355490485406245000 = (25176680531542607594501 : Int) * 5274355490485406245000 := rfl
  have hBridge12 : (q11EdgeS003G037082X + frequencyEdge 2) = q11EdgeS003G037082F02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G037082F02LogArgument_exact : q11EdgeS003G037082F02U ^ 2 + q11EdgeS003G037082Y ^ 2 = q11EdgeS003G037082F02LogArgument := by
  have hBridge1 : q11EdgeS003G037082F02U = N3.frac (25176680531542607594501) (5274355490485406245000) := rfl
  have hInt2 : (5274355490485406245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5274355490485406245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (27818825840013550286627689322685000025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (25176680531542607594501 : Int) * (25176680531542607594501 : Int) * (27818825840013550286627689322685000025000000 : Int) = (633865242587356558082186561721672161645439001 : Int) * 5274355490485406245000 * 5274355490485406245000 := rfl
  have hBridge6 : (q11EdgeS003G037082F02U * q11EdgeS003G037082F02U) = N3.frac (633865242587356558082186561721672161645439001) (27818825840013550286627689322685000025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G037082F02U ^ 2) = (q11EdgeS003G037082F02U * q11EdgeS003G037082F02U) := pow_two q11EdgeS003G037082F02U
  have hBridge8 : (q11EdgeS003G037082F02U ^ 2) = N3.frac (633865242587356558082186561721672161645439001) (27818825840013550286627689322685000025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G037082Y = N3.frac (536422898030000000) (1054871098097081249) := rfl
  have hInt10 : (1054871098097081249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1054871098097081249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1112753033600542011465107572907400001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (536422898030000000 : Int) * (536422898030000000 : Int) * (1112753033600542011465107572907400001 : Int) = (287749525530903777880900000000000000 : Int) * 1054871098097081249 * 1054871098097081249 := rfl
  have hBridge14 : (q11EdgeS003G037082Y * q11EdgeS003G037082Y) = N3.frac (287749525530903777880900000000000000) (1112753033600542011465107572907400001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS003G037082Y ^ 2) = (q11EdgeS003G037082Y * q11EdgeS003G037082Y) := pow_two q11EdgeS003G037082Y
  have hBridge16 : (q11EdgeS003G037082Y ^ 2) = N3.frac (287749525530903777880900000000000000) (1112753033600542011465107572907400001) := hBridge15.trans hBridge14
  have hInt17 : (27818825840013550286627689322685000025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1112753033600542011465107572907400001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (27818825840013550286627689322685000025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((633865242587356558082186561721672161645439001 : Int) * 1112753033600542011465107572907400001 + (287749525530903777880900000000000000 : Int) * 27818825840013550286627689322685000025000000) * (27818825840013550286627689322685000025000000 : Int) = (641058980725629152529209061721672161645439001 : Int) * 27818825840013550286627689322685000025000000 * 1112753033600542011465107572907400001 := rfl
  have hBridge21 : ((q11EdgeS003G037082F02U ^ 2) + (q11EdgeS003G037082Y ^ 2)) = N3.frac (641058980725629152529209061721672161645439001) (27818825840013550286627689322685000025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G037082F02LogArgument = N3.frac (641058980725629152529209061721672161645439001) (27818825840013550286627689322685000025000000) := rfl
  have hInt23 : (27818825840013550286627689322685000025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (27818825840013550286627689322685000025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (641058980725629152529209061721672161645439001 : Int) * 27818825840013550286627689322685000025000000 = (641058980725629152529209061721672161645439001 : Int) * 27818825840013550286627689322685000025000000 := rfl
  have hBridge26 : ((q11EdgeS003G037082F02U ^ 2) + (q11EdgeS003G037082Y ^ 2)) = q11EdgeS003G037082F02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G037082F02AtanArgument_exact : q11EdgeS003G037082F02U / q11EdgeS003G037082Y = q11EdgeS003G037082F02AtanArgument := by
  have hBridge1 : q11EdgeS003G037082F02U = N3.frac (25176680531542607594501) (5274355490485406245000) := rfl
  have hBridge2 : q11EdgeS003G037082Y = N3.frac (536422898030000000) (1054871098097081249) := rfl
  have hInt3 : (5274355490485406245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1054871098097081249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2682114490150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (536422898030000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (25176680531542607594501 : Int) * 1054871098097081249 * (2682114490150000000000 : Int) = (25176680531542607594501 : Int) * 5274355490485406245000 * (536422898030000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G037082F02U / q11EdgeS003G037082Y) = N3.frac (25176680531542607594501) (2682114490150000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G037082F02AtanArgument = N3.frac (25176680531542607594501) (2682114490150000000000) := rfl
  have hInt10 : (2682114490150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2682114490150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (25176680531542607594501 : Int) * 2682114490150000000000 = (25176680531542607594501 : Int) * 2682114490150000000000 := rfl
  have hBridge13 : (q11EdgeS003G037082F02U / q11EdgeS003G037082Y) = q11EdgeS003G037082F02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G037082F02LogK : Int := 5
def q11EdgeS003G037082F02LogDown : Rat := ((197947057353 : Rat) / 274877906944)
def q11EdgeS003G037082F02LogUp : Rat := ((791788229413 : Rat) / 1099511627776)
def q11EdgeS003G037082F02LogY : Rat := ((-76930849591 : Rat) / 472824964297)
theorem q11EdgeS003G037082F02LogK_exact : logRed q11EdgeS003G037082F02LogArgument = q11EdgeS003G037082F02LogK := by
  have hBridge1 : q11EdgeS003G037082F02LogArgument = N3.frac (641058980725629152529209061721672161645439001) (27818825840013550286627689322685000025000000) := rfl
  have hInt2 : (27818825840013550286627689322685000025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-13233553581188893153443311551833745224438999 : Int) * 641058980725629152529209061721672161645439001 + (304954940187756647442142906769416068349490692 : Int) * 27818825840013550286627689322685000025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G037082F02LogArgument.num = (641058980725629152529209061721672161645439001 : Int) ∧ q11EdgeS003G037082F02LogArgument.den = (27818825840013550286627689322685000025000000 : Nat) := N3.canonical hInt2 (-13233553581188893153443311551833745224438999) (304954940187756647442142906769416068349490692) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 148 ≤ 641058980725629152529209061721672161645439001 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (641058980725629152529209061721672161645439001 : Nat) < 2 ^ (148 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 641058980725629152529209061721672161645439001 = 148 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 27818825840013550286627689322685000025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (27818825840013550286627689322685000025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 27818825840013550286627689322685000025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt12 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt13 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge14 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (4 : Int) = (16 : Rat) := hBridge14
  have hBridge16 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge15.trans hBridge11
  have hInt17 : (27818825840013550286627689322685000025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (445101213440216804586043029162960000400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (641058980725629152529209061721672161645439001 : Int) * 1 * (445101213440216804586043029162960000400000000 : Int) = (641058980725629152529209061721672161645439001 : Int) * 27818825840013550286627689322685000025000000 * (16 : Int) := rfl
  have hBridge22 : (q11EdgeS003G037082F02LogArgument / pow2z (4 : Int)) = N3.frac (641058980725629152529209061721672161645439001) (445101213440216804586043029162960000400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (445101213440216804586043029162960000400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 445101213440216804586043029162960000399999999 rfl
  have hInt41 : (4 : Int) * 445101213440216804586043029162960000400000000 < (641058980725629152529209061721672161645439001 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 142772088416020239243455068513176483336317002 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS003G037082F02LogArgument / pow2z (4 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (148 : Int) - 144 = 4 := rfl
  have he : (Nat.log2 q11EdgeS003G037082F02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G037082F02LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 641058980725629152529209061721672161645439001 : Int) - (Nat.log2 27818825840013550286627689322685000025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS003G037082F02LogArgument (4) he hBridge42
theorem q11EdgeS003G037082F02LogDown_exact : rdn (q11EdgeS003G037082F02LogArgument / pow2z q11EdgeS003G037082F02LogK) = q11EdgeS003G037082F02LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G037082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS003G037082F02LogK]
  have hBridge8 : pow2z q11EdgeS003G037082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G037082F02LogArgument = N3.frac (641058980725629152529209061721672161645439001) (27818825840013550286627689322685000025000000) := rfl
  have hInt10 : (27818825840013550286627689322685000025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (890202426880433609172086058325920000800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (641058980725629152529209061721672161645439001 : Int) * 1 * (890202426880433609172086058325920000800000000 : Int) = (641058980725629152529209061721672161645439001 : Int) * 27818825840013550286627689322685000025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS003G037082F02LogArgument / pow2z q11EdgeS003G037082F02LogK) = N3.frac (641058980725629152529209061721672161645439001) (890202426880433609172086058325920000800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (890202426880433609172086058325920000800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (791788229412 : Int) * 890202426880433609172086058325920000800000000 ≤ (641058980725629152529209061721672161645439001 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 135997105927219503035053248011607026025291776 rfl
  have hInt18 : (641058980725629152529209061721672161645439001 : Int) * 1099511627776 < ((791788229412 : Int)+1) * 890202426880433609172086058325920000800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 754205320953214106137032810314312974774708223 rfl
  have hBridge19 : (rdn (q11EdgeS003G037082F02LogArgument / pow2z q11EdgeS003G037082F02LogK)) = N3.frac (791788229412) 1099511627776 := root129_rdn_cert (791788229412 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G037082F02LogDown = N3.frac (197947057353) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (791788229412 : Int) * 274877906944 = (197947057353 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G037082F02LogArgument / pow2z q11EdgeS003G037082F02LogK)) = q11EdgeS003G037082F02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G037082F02LogUp_exact : rup (q11EdgeS003G037082F02LogArgument / pow2z q11EdgeS003G037082F02LogK) = q11EdgeS003G037082F02LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G037082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS003G037082F02LogK]
  have hBridge8 : pow2z q11EdgeS003G037082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G037082F02LogArgument = N3.frac (641058980725629152529209061721672161645439001) (27818825840013550286627689322685000025000000) := rfl
  have hInt10 : (27818825840013550286627689322685000025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (890202426880433609172086058325920000800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (641058980725629152529209061721672161645439001 : Int) * 1 * (890202426880433609172086058325920000800000000 : Int) = (641058980725629152529209061721672161645439001 : Int) * 27818825840013550286627689322685000025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS003G037082F02LogArgument / pow2z q11EdgeS003G037082F02LogK) = N3.frac (641058980725629152529209061721672161645439001) (890202426880433609172086058325920000800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (890202426880433609172086058325920000800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((791788229413 : Int)-1) * 890202426880433609172086058325920000800000000 < (641058980725629152529209061721672161645439001 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 135997105927219503035053248011607026025291775 rfl
  have hInt18 : (641058980725629152529209061721672161645439001 : Int) * 1099511627776 ≤ (791788229413 : Int) * 890202426880433609172086058325920000800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 754205320953214106137032810314312974774708224 rfl
  have hBridge19 : (rup (q11EdgeS003G037082F02LogArgument / pow2z q11EdgeS003G037082F02LogK)) = N3.frac (791788229413) 1099511627776 := root129_rup_cert (791788229413 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G037082F02LogUp = N3.frac (791788229413) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (791788229413 : Int) * 1099511627776 = (791788229413 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G037082F02LogArgument / pow2z q11EdgeS003G037082F02LogK)) = q11EdgeS003G037082F02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G037082F02LogY_exact : logCoordinate q11EdgeS003G037082F02LogDown = q11EdgeS003G037082F02LogY := by
  have hBridge1 : q11EdgeS003G037082F02LogDown = N3.frac (197947057353) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((197947057353 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-76930849591 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS003G037082F02LogDown - (1 : Rat)) = N3.frac (-76930849591) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((197947057353 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (472824964297 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS003G037082F02LogDown + (1 : Rat)) = N3.frac (472824964297) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (472824964297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (472824964297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-76930849591 : Int) * 274877906944 * (472824964297 : Int) = (-76930849591 : Int) * 274877906944 * (472824964297 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G037082F02LogDown - (1 : Rat)) / (q11EdgeS003G037082F02LogDown + (1 : Rat))) = N3.frac (-76930849591) (472824964297) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G037082F02LogDown = ((q11EdgeS003G037082F02LogDown - (1 : Rat)) / (q11EdgeS003G037082F02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G037082F02LogDown = N3.frac (-76930849591) (472824964297) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G037082F02LogY = N3.frac (-76930849591) (472824964297) := rfl
  have hInt23 : (472824964297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (472824964297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-76930849591 : Int) * 472824964297 = (-76930849591 : Int) * 472824964297 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G037082F02LogDown = q11EdgeS003G037082F02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G037082F02LogH0 : Rat := ((278924206853819208060534660307213683830505600751537580750229326902183474860623887532434222399007566237742348339909154676 : Rat) / 276445282584382082074369588684969157463251804783019815883118653028174578452180571977708809606615751124512378458485324255)
def q11EdgeS003G037082F02LogH1 : Rat := ((418853551409716581516536580494188422446599736223952179210278680301871312704664877591231370999941 : Rat) / 1236540617279249203943575683972289174061899905383608652880359981184683431506778431462751954411695)
def q11EdgeS003G037082F02LogH2 : Rat := ((1127567533923848215779239445439535585514468787070834552111082372750318496 : Rat) / 5531050064906154202236811880748479636842842751826069554862232781563657855)
def q11EdgeS003G037082F02LogH3 : Rat := ((721738344846970590016975643781128492625121118585 : Rat) / 4948080862529343733449539749509153055848889252419)
def q11EdgeS003G037082F02LogH4 : Rat := ((2512463116056190155551828 : Rat) / 22132781239383473145716691)
def q11EdgeS003G037082F02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G037082F02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G037082F02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G037082F02LogP1 : Rat := ((5918355618793064867281 : Rat) / 223563446862459324704209)
def q11EdgeS003G037082F02LogP2 : Rat := ((35026933230499441750050813353031430144332961 : Rat) / 49980614773023674075247876257668212685342315681)
def q11EdgeS003G037082F02LogP3 : Rat := ((207301847093815890180983471346231620592115504343361940389738749041 : Rat) / 11173838514961927681286488647976726539076450003689029403762086427401329)
def q11EdgeS003G037082F02LogP4 : Rat := ((1226886051533866058562857818909342462633845128219811170000082151247629256760463631027521 : Rat) / 2498061853089392331199142795903614493054343243199209399758302992292289760619754406995458493761)
def q11EdgeS003G037082F02LogP5 : Rat := ((7261147956714293928583622190888317006164383203841337865179492233628928800967752476055037784511846295523440401 : Rat) / 558475318352287034493675936737311429218690514713171345218421521269039552428647620156987494154779295201035107996940049)
def q11EdgeS003G037082F02LogP6 : Rat := ((42974055808507823633735497023541133789125007539946432959444830622715193176035398368035432430951406581688969407678091584043578419681 : Rat) / 124854667158446577342608672709197470838600957632061301268884578944366912876913006670218244063177036632911580090302230847382495096484030966241)
theorem q11EdgeS003G037082F02LogH6_exact : hsum (q11EdgeS003G037082F02LogY ^ 2) 6 0 = q11EdgeS003G037082F02LogH6 := by
  have hBridge1 : q11EdgeS003G037082F02LogY = N3.frac (-76930849591) (472824964297) := rfl
  have hInt2 : (472824964297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (472824964297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (223563446862459324704209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-76930849591 : Int) * (-76930849591 : Int) * (223563446862459324704209 : Int) = (5918355618793064867281 : Int) * 472824964297 * 472824964297 := rfl
  have hBridge6 : (q11EdgeS003G037082F02LogY * q11EdgeS003G037082F02LogY) = N3.frac (5918355618793064867281) (223563446862459324704209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G037082F02LogY ^ 2) = (q11EdgeS003G037082F02LogY * q11EdgeS003G037082F02LogY) := pow_two q11EdgeS003G037082F02LogY
  have hBridge8 : (q11EdgeS003G037082F02LogY ^ 2) = N3.frac (5918355618793064867281) (223563446862459324704209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G037082F02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G037082F02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G037082F02LogH5_exact : hsum (q11EdgeS003G037082F02LogY ^ 2) 5 1 = q11EdgeS003G037082F02LogH5 := by
  have hBridge1 : q11EdgeS003G037082F02LogY = N3.frac (-76930849591) (472824964297) := rfl
  have hInt2 : (472824964297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (472824964297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (223563446862459324704209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-76930849591 : Int) * (-76930849591 : Int) * (223563446862459324704209 : Int) = (5918355618793064867281 : Int) * 472824964297 * 472824964297 := rfl
  have hBridge6 : (q11EdgeS003G037082F02LogY * q11EdgeS003G037082F02LogY) = N3.frac (5918355618793064867281) (223563446862459324704209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G037082F02LogY ^ 2) = (q11EdgeS003G037082F02LogY * q11EdgeS003G037082F02LogY) := pow_two q11EdgeS003G037082F02LogY
  have hBridge8 : (q11EdgeS003G037082F02LogY ^ 2) = N3.frac (5918355618793064867281) (223563446862459324704209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G037082F02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G037082F02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (223563446862459324704209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (5918355618793064867281 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 223563446862459324704209 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G037082F02LogY ^ 2) * q11EdgeS003G037082F02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G037082F02LogY ^ 2) * q11EdgeS003G037082F02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G037082F02LogY ^ 2) * q11EdgeS003G037082F02LogH6)) = q11EdgeS003G037082F02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G037082F02LogY ^ 2) 5 0 q11EdgeS003G037082F02LogH6 q11EdgeS003G037082F02LogH5 q11EdgeS003G037082F02LogH6_exact hBridge32
theorem q11EdgeS003G037082F02LogH4_exact : hsum (q11EdgeS003G037082F02LogY ^ 2) 4 2 = q11EdgeS003G037082F02LogH4 := by
  have hBridge1 : q11EdgeS003G037082F02LogY = N3.frac (-76930849591) (472824964297) := rfl
  have hInt2 : (472824964297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (472824964297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (223563446862459324704209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-76930849591 : Int) * (-76930849591 : Int) * (223563446862459324704209 : Int) = (5918355618793064867281 : Int) * 472824964297 * 472824964297 := rfl
  have hBridge6 : (q11EdgeS003G037082F02LogY * q11EdgeS003G037082F02LogY) = N3.frac (5918355618793064867281) (223563446862459324704209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G037082F02LogY ^ 2) = (q11EdgeS003G037082F02LogY * q11EdgeS003G037082F02LogY) := pow_two q11EdgeS003G037082F02LogY
  have hBridge8 : (q11EdgeS003G037082F02LogY ^ 2) = N3.frac (5918355618793064867281) (223563446862459324704209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G037082F02LogH4 = N3.frac (2512463116056190155551828) (22132781239383473145716691) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G037082F02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (223563446862459324704209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2459197915487052571746299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (5918355618793064867281 : Int) * (1 : Int) * (2459197915487052571746299 : Int) = (5918355618793064867281 : Int) * 223563446862459324704209 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G037082F02LogY ^ 2) * q11EdgeS003G037082F02LogH5) = N3.frac (5918355618793064867281) (2459197915487052571746299) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2459197915487052571746299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (22132781239383473145716691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2459197915487052571746299 + (5918355618793064867281 : Int) * 9) * (22132781239383473145716691 : Int) = (2512463116056190155551828 : Int) * 9 * 2459197915487052571746299 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G037082F02LogY ^ 2) * q11EdgeS003G037082F02LogH5)) = N3.frac (2512463116056190155551828) (22132781239383473145716691) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (22132781239383473145716691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (22132781239383473145716691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2512463116056190155551828 : Int) * 22132781239383473145716691 = (2512463116056190155551828 : Int) * 22132781239383473145716691 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G037082F02LogY ^ 2) * q11EdgeS003G037082F02LogH5)) = q11EdgeS003G037082F02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G037082F02LogY ^ 2) 4 1 q11EdgeS003G037082F02LogH5 q11EdgeS003G037082F02LogH4 q11EdgeS003G037082F02LogH5_exact hBridge32
theorem q11EdgeS003G037082F02LogH3_exact : hsum (q11EdgeS003G037082F02LogY ^ 2) 3 3 = q11EdgeS003G037082F02LogH3 := by
  have hBridge1 : q11EdgeS003G037082F02LogY = N3.frac (-76930849591) (472824964297) := rfl
  have hInt2 : (472824964297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (472824964297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (223563446862459324704209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-76930849591 : Int) * (-76930849591 : Int) * (223563446862459324704209 : Int) = (5918355618793064867281 : Int) * 472824964297 * 472824964297 := rfl
  have hBridge6 : (q11EdgeS003G037082F02LogY * q11EdgeS003G037082F02LogY) = N3.frac (5918355618793064867281) (223563446862459324704209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G037082F02LogY ^ 2) = (q11EdgeS003G037082F02LogY * q11EdgeS003G037082F02LogY) := pow_two q11EdgeS003G037082F02LogY
  have hBridge8 : (q11EdgeS003G037082F02LogY ^ 2) = N3.frac (5918355618793064867281) (223563446862459324704209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G037082F02LogH3 = N3.frac (721738344846970590016975643781128492625121118585) (4948080862529343733449539749509153055848889252419) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G037082F02LogH4 = N3.frac (2512463116056190155551828) (22132781239383473145716691) := rfl
  have hInt19 : (223563446862459324704209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (22132781239383473145716691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4948080862529343733449539749509153055848889252419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (5918355618793064867281 : Int) * (2512463116056190155551828 : Int) * (4948080862529343733449539749509153055848889252419 : Int) = (14869650199921485238469965279820913218136939668 : Int) * 223563446862459324704209 * 22132781239383473145716691 := rfl
  have hBridge23 : ((q11EdgeS003G037082F02LogY ^ 2) * q11EdgeS003G037082F02LogH4) = N3.frac (14869650199921485238469965279820913218136939668) (4948080862529343733449539749509153055848889252419) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4948080862529343733449539749509153055848889252419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4948080862529343733449539749509153055848889252419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4948080862529343733449539749509153055848889252419 + (14869650199921485238469965279820913218136939668 : Int) * 7) * (4948080862529343733449539749509153055848889252419 : Int) = (721738344846970590016975643781128492625121118585 : Int) * 7 * 4948080862529343733449539749509153055848889252419 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G037082F02LogY ^ 2) * q11EdgeS003G037082F02LogH4)) = N3.frac (721738344846970590016975643781128492625121118585) (4948080862529343733449539749509153055848889252419) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4948080862529343733449539749509153055848889252419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4948080862529343733449539749509153055848889252419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (721738344846970590016975643781128492625121118585 : Int) * 4948080862529343733449539749509153055848889252419 = (721738344846970590016975643781128492625121118585 : Int) * 4948080862529343733449539749509153055848889252419 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G037082F02LogY ^ 2) * q11EdgeS003G037082F02LogH4)) = q11EdgeS003G037082F02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G037082F02LogY ^ 2) 3 2 q11EdgeS003G037082F02LogH4 q11EdgeS003G037082F02LogH3 q11EdgeS003G037082F02LogH4_exact hBridge32
theorem q11EdgeS003G037082F02LogH2_exact : hsum (q11EdgeS003G037082F02LogY ^ 2) 2 4 = q11EdgeS003G037082F02LogH2 := by
  have hBridge1 : q11EdgeS003G037082F02LogY = N3.frac (-76930849591) (472824964297) := rfl
  have hInt2 : (472824964297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (472824964297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (223563446862459324704209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-76930849591 : Int) * (-76930849591 : Int) * (223563446862459324704209 : Int) = (5918355618793064867281 : Int) * 472824964297 * 472824964297 := rfl
  have hBridge6 : (q11EdgeS003G037082F02LogY * q11EdgeS003G037082F02LogY) = N3.frac (5918355618793064867281) (223563446862459324704209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G037082F02LogY ^ 2) = (q11EdgeS003G037082F02LogY * q11EdgeS003G037082F02LogY) := pow_two q11EdgeS003G037082F02LogY
  have hBridge8 : (q11EdgeS003G037082F02LogY ^ 2) = N3.frac (5918355618793064867281) (223563446862459324704209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G037082F02LogH2 = N3.frac (1127567533923848215779239445439535585514468787070834552111082372750318496) (5531050064906154202236811880748479636842842751826069554862232781563657855) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G037082F02LogH3 = N3.frac (721738344846970590016975643781128492625121118585) (4948080862529343733449539749509153055848889252419) := rfl
  have hInt19 : (223563446862459324704209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4948080862529343733449539749509153055848889252419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1106210012981230840447362376149695927368568550365213910972446556312731571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (5918355618793064867281 : Int) * (721738344846970590016975643781128492625121118585 : Int) * (1106210012981230840447362376149695927368568550365213910972446556312731571 : Int) = (4271504188523475066375413857967931629180047341124128227727163287517385 : Int) * 223563446862459324704209 * 4948080862529343733449539749509153055848889252419 := rfl
  have hBridge23 : ((q11EdgeS003G037082F02LogY ^ 2) * q11EdgeS003G037082F02LogH3) = N3.frac (4271504188523475066375413857967931629180047341124128227727163287517385) (1106210012981230840447362376149695927368568550365213910972446556312731571) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1106210012981230840447362376149695927368568550365213910972446556312731571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5531050064906154202236811880748479636842842751826069554862232781563657855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1106210012981230840447362376149695927368568550365213910972446556312731571 + (4271504188523475066375413857967931629180047341124128227727163287517385 : Int) * 5) * (5531050064906154202236811880748479636842842751826069554862232781563657855 : Int) = (1127567533923848215779239445439535585514468787070834552111082372750318496 : Int) * 5 * 1106210012981230840447362376149695927368568550365213910972446556312731571 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G037082F02LogY ^ 2) * q11EdgeS003G037082F02LogH3)) = N3.frac (1127567533923848215779239445439535585514468787070834552111082372750318496) (5531050064906154202236811880748479636842842751826069554862232781563657855) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5531050064906154202236811880748479636842842751826069554862232781563657855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5531050064906154202236811880748479636842842751826069554862232781563657855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1127567533923848215779239445439535585514468787070834552111082372750318496 : Int) * 5531050064906154202236811880748479636842842751826069554862232781563657855 = (1127567533923848215779239445439535585514468787070834552111082372750318496 : Int) * 5531050064906154202236811880748479636842842751826069554862232781563657855 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G037082F02LogY ^ 2) * q11EdgeS003G037082F02LogH3)) = q11EdgeS003G037082F02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G037082F02LogY ^ 2) 2 3 q11EdgeS003G037082F02LogH3 q11EdgeS003G037082F02LogH2 q11EdgeS003G037082F02LogH3_exact hBridge32
theorem q11EdgeS003G037082F02LogH1_exact : hsum (q11EdgeS003G037082F02LogY ^ 2) 1 5 = q11EdgeS003G037082F02LogH1 := by
  have hBridge1 : q11EdgeS003G037082F02LogY = N3.frac (-76930849591) (472824964297) := rfl
  have hInt2 : (472824964297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (472824964297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (223563446862459324704209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-76930849591 : Int) * (-76930849591 : Int) * (223563446862459324704209 : Int) = (5918355618793064867281 : Int) * 472824964297 * 472824964297 := rfl
  have hBridge6 : (q11EdgeS003G037082F02LogY * q11EdgeS003G037082F02LogY) = N3.frac (5918355618793064867281) (223563446862459324704209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G037082F02LogY ^ 2) = (q11EdgeS003G037082F02LogY * q11EdgeS003G037082F02LogY) := pow_two q11EdgeS003G037082F02LogY
  have hBridge8 : (q11EdgeS003G037082F02LogY ^ 2) = N3.frac (5918355618793064867281) (223563446862459324704209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G037082F02LogH1 = N3.frac (418853551409716581516536580494188422446599736223952179210278680301871312704664877591231370999941) (1236540617279249203943575683972289174061899905383608652880359981184683431506778431462751954411695) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G037082F02LogH2 = N3.frac (1127567533923848215779239445439535585514468787070834552111082372750318496) (5531050064906154202236811880748479636842842751826069554862232781563657855) := rfl
  have hInt19 : (223563446862459324704209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5531050064906154202236811880748479636842842751826069554862232781563657855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1236540617279249203943575683972289174061899905383608652880359981184683431506778431462751954411695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (5918355618793064867281 : Int) * (1127567533923848215779239445439535585514468787070834552111082372750318496 : Int) * (1236540617279249203943575683972289174061899905383608652880359981184683431506778431462751954411695 : Int) = (6673345649966846868678019170092031092633101096082628250158686573643502202405400436980719529376 : Int) * 223563446862459324704209 * 5531050064906154202236811880748479636842842751826069554862232781563657855 := rfl
  have hBridge23 : ((q11EdgeS003G037082F02LogY ^ 2) * q11EdgeS003G037082F02LogH2) = N3.frac (6673345649966846868678019170092031092633101096082628250158686573643502202405400436980719529376) (1236540617279249203943575683972289174061899905383608652880359981184683431506778431462751954411695) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1236540617279249203943575683972289174061899905383608652880359981184683431506778431462751954411695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1236540617279249203943575683972289174061899905383608652880359981184683431506778431462751954411695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1236540617279249203943575683972289174061899905383608652880359981184683431506778431462751954411695 + (6673345649966846868678019170092031092633101096082628250158686573643502202405400436980719529376 : Int) * 3) * (1236540617279249203943575683972289174061899905383608652880359981184683431506778431462751954411695 : Int) = (418853551409716581516536580494188422446599736223952179210278680301871312704664877591231370999941 : Int) * 3 * 1236540617279249203943575683972289174061899905383608652880359981184683431506778431462751954411695 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G037082F02LogY ^ 2) * q11EdgeS003G037082F02LogH2)) = N3.frac (418853551409716581516536580494188422446599736223952179210278680301871312704664877591231370999941) (1236540617279249203943575683972289174061899905383608652880359981184683431506778431462751954411695) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1236540617279249203943575683972289174061899905383608652880359981184683431506778431462751954411695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1236540617279249203943575683972289174061899905383608652880359981184683431506778431462751954411695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (418853551409716581516536580494188422446599736223952179210278680301871312704664877591231370999941 : Int) * 1236540617279249203943575683972289174061899905383608652880359981184683431506778431462751954411695 = (418853551409716581516536580494188422446599736223952179210278680301871312704664877591231370999941 : Int) * 1236540617279249203943575683972289174061899905383608652880359981184683431506778431462751954411695 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G037082F02LogY ^ 2) * q11EdgeS003G037082F02LogH2)) = q11EdgeS003G037082F02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G037082F02LogY ^ 2) 1 4 q11EdgeS003G037082F02LogH2 q11EdgeS003G037082F02LogH1 q11EdgeS003G037082F02LogH2_exact hBridge32
theorem q11EdgeS003G037082F02LogH0_exact : hsum (q11EdgeS003G037082F02LogY ^ 2) 0 6 = q11EdgeS003G037082F02LogH0 := by
  have hBridge1 : q11EdgeS003G037082F02LogY = N3.frac (-76930849591) (472824964297) := rfl
  have hInt2 : (472824964297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (472824964297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (223563446862459324704209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-76930849591 : Int) * (-76930849591 : Int) * (223563446862459324704209 : Int) = (5918355618793064867281 : Int) * 472824964297 * 472824964297 := rfl
  have hBridge6 : (q11EdgeS003G037082F02LogY * q11EdgeS003G037082F02LogY) = N3.frac (5918355618793064867281) (223563446862459324704209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G037082F02LogY ^ 2) = (q11EdgeS003G037082F02LogY * q11EdgeS003G037082F02LogY) := pow_two q11EdgeS003G037082F02LogY
  have hBridge8 : (q11EdgeS003G037082F02LogY ^ 2) = N3.frac (5918355618793064867281) (223563446862459324704209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G037082F02LogH0 = N3.frac (278924206853819208060534660307213683830505600751537580750229326902183474860623887532434222399007566237742348339909154676) (276445282584382082074369588684969157463251804783019815883118653028174578452180571977708809606615751124512378458485324255) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G037082F02LogH1 = N3.frac (418853551409716581516536580494188422446599736223952179210278680301871312704664877591231370999941) (1236540617279249203943575683972289174061899905383608652880359981184683431506778431462751954411695) := rfl
  have hInt19 : (223563446862459324704209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1236540617279249203943575683972289174061899905383608652880359981184683431506778431462751954411695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (276445282584382082074369588684969157463251804783019815883118653028174578452180571977708809606615751124512378458485324255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (5918355618793064867281 : Int) * (418853551409716581516536580494188422446599736223952179210278680301871312704664877591231370999941 : Int) * (276445282584382082074369588684969157463251804783019815883118653028174578452180571977708809606615751124512378458485324255 : Int) = (2478924269437125986165071622244526367253795968517764867110673874008896408443315554725412792391815113229969881423830421 : Int) * 223563446862459324704209 * 1236540617279249203943575683972289174061899905383608652880359981184683431506778431462751954411695 := rfl
  have hBridge23 : ((q11EdgeS003G037082F02LogY ^ 2) * q11EdgeS003G037082F02LogH1) = N3.frac (2478924269437125986165071622244526367253795968517764867110673874008896408443315554725412792391815113229969881423830421) (276445282584382082074369588684969157463251804783019815883118653028174578452180571977708809606615751124512378458485324255) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (276445282584382082074369588684969157463251804783019815883118653028174578452180571977708809606615751124512378458485324255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (276445282584382082074369588684969157463251804783019815883118653028174578452180571977708809606615751124512378458485324255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 276445282584382082074369588684969157463251804783019815883118653028174578452180571977708809606615751124512378458485324255 + (2478924269437125986165071622244526367253795968517764867110673874008896408443315554725412792391815113229969881423830421 : Int) * 1) * (276445282584382082074369588684969157463251804783019815883118653028174578452180571977708809606615751124512378458485324255 : Int) = (278924206853819208060534660307213683830505600751537580750229326902183474860623887532434222399007566237742348339909154676 : Int) * 1 * 276445282584382082074369588684969157463251804783019815883118653028174578452180571977708809606615751124512378458485324255 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G037082F02LogY ^ 2) * q11EdgeS003G037082F02LogH1)) = N3.frac (278924206853819208060534660307213683830505600751537580750229326902183474860623887532434222399007566237742348339909154676) (276445282584382082074369588684969157463251804783019815883118653028174578452180571977708809606615751124512378458485324255) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (276445282584382082074369588684969157463251804783019815883118653028174578452180571977708809606615751124512378458485324255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (276445282584382082074369588684969157463251804783019815883118653028174578452180571977708809606615751124512378458485324255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (278924206853819208060534660307213683830505600751537580750229326902183474860623887532434222399007566237742348339909154676 : Int) * 276445282584382082074369588684969157463251804783019815883118653028174578452180571977708809606615751124512378458485324255 = (278924206853819208060534660307213683830505600751537580750229326902183474860623887532434222399007566237742348339909154676 : Int) * 276445282584382082074369588684969157463251804783019815883118653028174578452180571977708809606615751124512378458485324255 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G037082F02LogY ^ 2) * q11EdgeS003G037082F02LogH1)) = q11EdgeS003G037082F02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G037082F02LogY ^ 2) 0 5 q11EdgeS003G037082F02LogH1 q11EdgeS003G037082F02LogH0 q11EdgeS003G037082F02LogH1_exact hBridge32
theorem q11EdgeS003G037082F02LogP0_exact : (q11EdgeS003G037082F02LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G037082F02LogP0 := by
  have hBridge1 : q11EdgeS003G037082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G037082F02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G037082F02LogP1_exact : (q11EdgeS003G037082F02LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G037082F02LogP1 := by
  have hBridge1 : q11EdgeS003G037082F02LogP1 = N3.frac (5918355618793064867281) (223563446862459324704209) := rfl
  have hBridge2 : q11EdgeS003G037082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G037082F02LogY = N3.frac (-76930849591) (472824964297) := rfl
  have hInt4 : (472824964297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (472824964297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (223563446862459324704209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-76930849591 : Int) * (-76930849591 : Int) * (223563446862459324704209 : Int) = (5918355618793064867281 : Int) * 472824964297 * 472824964297 := rfl
  have hBridge8 : (q11EdgeS003G037082F02LogY * q11EdgeS003G037082F02LogY) = N3.frac (5918355618793064867281) (223563446862459324704209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G037082F02LogY ^ 2) = (q11EdgeS003G037082F02LogY * q11EdgeS003G037082F02LogY) := pow_two q11EdgeS003G037082F02LogY
  have hBridge10 : (q11EdgeS003G037082F02LogY ^ 2) = N3.frac (5918355618793064867281) (223563446862459324704209) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (223563446862459324704209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (223563446862459324704209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (5918355618793064867281 : Int) * (223563446862459324704209 : Int) = (5918355618793064867281 : Int) * 1 * 223563446862459324704209 := rfl
  have hBridge15 : (q11EdgeS003G037082F02LogP0 * (q11EdgeS003G037082F02LogY ^ 2)) = N3.frac (5918355618793064867281) (223563446862459324704209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (223563446862459324704209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (223563446862459324704209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5918355618793064867281 : Int) * 223563446862459324704209 = (5918355618793064867281 : Int) * 223563446862459324704209 := rfl
  have hBridge19 : (q11EdgeS003G037082F02LogP0 * (q11EdgeS003G037082F02LogY ^ 2)) = q11EdgeS003G037082F02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G037082F02LogY ^ 2) 0 q11EdgeS003G037082F02LogP0 q11EdgeS003G037082F02LogP1 q11EdgeS003G037082F02LogP0_exact hBridge19
theorem q11EdgeS003G037082F02LogP2_exact : (q11EdgeS003G037082F02LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G037082F02LogP2 := by
  have hBridge1 : q11EdgeS003G037082F02LogP2 = N3.frac (35026933230499441750050813353031430144332961) (49980614773023674075247876257668212685342315681) := rfl
  have hBridge2 : q11EdgeS003G037082F02LogP1 = N3.frac (5918355618793064867281) (223563446862459324704209) := rfl
  have hBridge3 : q11EdgeS003G037082F02LogY = N3.frac (-76930849591) (472824964297) := rfl
  have hInt4 : (472824964297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (472824964297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (223563446862459324704209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-76930849591 : Int) * (-76930849591 : Int) * (223563446862459324704209 : Int) = (5918355618793064867281 : Int) * 472824964297 * 472824964297 := rfl
  have hBridge8 : (q11EdgeS003G037082F02LogY * q11EdgeS003G037082F02LogY) = N3.frac (5918355618793064867281) (223563446862459324704209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G037082F02LogY ^ 2) = (q11EdgeS003G037082F02LogY * q11EdgeS003G037082F02LogY) := pow_two q11EdgeS003G037082F02LogY
  have hBridge10 : (q11EdgeS003G037082F02LogY ^ 2) = N3.frac (5918355618793064867281) (223563446862459324704209) := hBridge9.trans hBridge8
  have hInt11 : (223563446862459324704209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (223563446862459324704209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (49980614773023674075247876257668212685342315681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5918355618793064867281 : Int) * (5918355618793064867281 : Int) * (49980614773023674075247876257668212685342315681 : Int) = (35026933230499441750050813353031430144332961 : Int) * 223563446862459324704209 * 223563446862459324704209 := rfl
  have hBridge15 : (q11EdgeS003G037082F02LogP1 * (q11EdgeS003G037082F02LogY ^ 2)) = N3.frac (35026933230499441750050813353031430144332961) (49980614773023674075247876257668212685342315681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (49980614773023674075247876257668212685342315681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (49980614773023674075247876257668212685342315681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (35026933230499441750050813353031430144332961 : Int) * 49980614773023674075247876257668212685342315681 = (35026933230499441750050813353031430144332961 : Int) * 49980614773023674075247876257668212685342315681 := rfl
  have hBridge19 : (q11EdgeS003G037082F02LogP1 * (q11EdgeS003G037082F02LogY ^ 2)) = q11EdgeS003G037082F02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G037082F02LogY ^ 2) 1 q11EdgeS003G037082F02LogP1 q11EdgeS003G037082F02LogP2 q11EdgeS003G037082F02LogP1_exact hBridge19
theorem q11EdgeS003G037082F02LogP3_exact : (q11EdgeS003G037082F02LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G037082F02LogP3 := by
  have hBridge1 : q11EdgeS003G037082F02LogP3 = N3.frac (207301847093815890180983471346231620592115504343361940389738749041) (11173838514961927681286488647976726539076450003689029403762086427401329) := rfl
  have hBridge2 : q11EdgeS003G037082F02LogP2 = N3.frac (35026933230499441750050813353031430144332961) (49980614773023674075247876257668212685342315681) := rfl
  have hBridge3 : q11EdgeS003G037082F02LogY = N3.frac (-76930849591) (472824964297) := rfl
  have hInt4 : (472824964297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (472824964297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (223563446862459324704209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-76930849591 : Int) * (-76930849591 : Int) * (223563446862459324704209 : Int) = (5918355618793064867281 : Int) * 472824964297 * 472824964297 := rfl
  have hBridge8 : (q11EdgeS003G037082F02LogY * q11EdgeS003G037082F02LogY) = N3.frac (5918355618793064867281) (223563446862459324704209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G037082F02LogY ^ 2) = (q11EdgeS003G037082F02LogY * q11EdgeS003G037082F02LogY) := pow_two q11EdgeS003G037082F02LogY
  have hBridge10 : (q11EdgeS003G037082F02LogY ^ 2) = N3.frac (5918355618793064867281) (223563446862459324704209) := hBridge9.trans hBridge8
  have hInt11 : (49980614773023674075247876257668212685342315681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (223563446862459324704209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11173838514961927681286488647976726539076450003689029403762086427401329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (35026933230499441750050813353031430144332961 : Int) * (5918355618793064867281 : Int) * (11173838514961927681286488647976726539076450003689029403762086427401329 : Int) = (207301847093815890180983471346231620592115504343361940389738749041 : Int) * 49980614773023674075247876257668212685342315681 * 223563446862459324704209 := rfl
  have hBridge15 : (q11EdgeS003G037082F02LogP2 * (q11EdgeS003G037082F02LogY ^ 2)) = N3.frac (207301847093815890180983471346231620592115504343361940389738749041) (11173838514961927681286488647976726539076450003689029403762086427401329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11173838514961927681286488647976726539076450003689029403762086427401329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11173838514961927681286488647976726539076450003689029403762086427401329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (207301847093815890180983471346231620592115504343361940389738749041 : Int) * 11173838514961927681286488647976726539076450003689029403762086427401329 = (207301847093815890180983471346231620592115504343361940389738749041 : Int) * 11173838514961927681286488647976726539076450003689029403762086427401329 := rfl
  have hBridge19 : (q11EdgeS003G037082F02LogP2 * (q11EdgeS003G037082F02LogY ^ 2)) = q11EdgeS003G037082F02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G037082F02LogY ^ 2) 2 q11EdgeS003G037082F02LogP2 q11EdgeS003G037082F02LogP3 q11EdgeS003G037082F02LogP2_exact hBridge19
theorem q11EdgeS003G037082F02LogP4_exact : (q11EdgeS003G037082F02LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G037082F02LogP4 := by
  have hBridge1 : q11EdgeS003G037082F02LogP4 = N3.frac (1226886051533866058562857818909342462633845128219811170000082151247629256760463631027521) (2498061853089392331199142795903614493054343243199209399758302992292289760619754406995458493761) := rfl
  have hBridge2 : q11EdgeS003G037082F02LogP3 = N3.frac (207301847093815890180983471346231620592115504343361940389738749041) (11173838514961927681286488647976726539076450003689029403762086427401329) := rfl
  have hBridge3 : q11EdgeS003G037082F02LogY = N3.frac (-76930849591) (472824964297) := rfl
  have hInt4 : (472824964297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (472824964297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (223563446862459324704209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-76930849591 : Int) * (-76930849591 : Int) * (223563446862459324704209 : Int) = (5918355618793064867281 : Int) * 472824964297 * 472824964297 := rfl
  have hBridge8 : (q11EdgeS003G037082F02LogY * q11EdgeS003G037082F02LogY) = N3.frac (5918355618793064867281) (223563446862459324704209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G037082F02LogY ^ 2) = (q11EdgeS003G037082F02LogY * q11EdgeS003G037082F02LogY) := pow_two q11EdgeS003G037082F02LogY
  have hBridge10 : (q11EdgeS003G037082F02LogY ^ 2) = N3.frac (5918355618793064867281) (223563446862459324704209) := hBridge9.trans hBridge8
  have hInt11 : (11173838514961927681286488647976726539076450003689029403762086427401329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (223563446862459324704209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2498061853089392331199142795903614493054343243199209399758302992292289760619754406995458493761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (207301847093815890180983471346231620592115504343361940389738749041 : Int) * (5918355618793064867281 : Int) * (2498061853089392331199142795903614493054343243199209399758302992292289760619754406995458493761 : Int) = (1226886051533866058562857818909342462633845128219811170000082151247629256760463631027521 : Int) * 11173838514961927681286488647976726539076450003689029403762086427401329 * 223563446862459324704209 := rfl
  have hBridge15 : (q11EdgeS003G037082F02LogP3 * (q11EdgeS003G037082F02LogY ^ 2)) = N3.frac (1226886051533866058562857818909342462633845128219811170000082151247629256760463631027521) (2498061853089392331199142795903614493054343243199209399758302992292289760619754406995458493761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2498061853089392331199142795903614493054343243199209399758302992292289760619754406995458493761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2498061853089392331199142795903614493054343243199209399758302992292289760619754406995458493761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1226886051533866058562857818909342462633845128219811170000082151247629256760463631027521 : Int) * 2498061853089392331199142795903614493054343243199209399758302992292289760619754406995458493761 = (1226886051533866058562857818909342462633845128219811170000082151247629256760463631027521 : Int) * 2498061853089392331199142795903614493054343243199209399758302992292289760619754406995458493761 := rfl
  have hBridge19 : (q11EdgeS003G037082F02LogP3 * (q11EdgeS003G037082F02LogY ^ 2)) = q11EdgeS003G037082F02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G037082F02LogY ^ 2) 3 q11EdgeS003G037082F02LogP3 q11EdgeS003G037082F02LogP4 q11EdgeS003G037082F02LogP3_exact hBridge19
theorem q11EdgeS003G037082F02LogP5_exact : (q11EdgeS003G037082F02LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G037082F02LogP5 := by
  have hBridge1 : q11EdgeS003G037082F02LogP5 = N3.frac (7261147956714293928583622190888317006164383203841337865179492233628928800967752476055037784511846295523440401) (558475318352287034493675936737311429218690514713171345218421521269039552428647620156987494154779295201035107996940049) := rfl
  have hBridge2 : q11EdgeS003G037082F02LogP4 = N3.frac (1226886051533866058562857818909342462633845128219811170000082151247629256760463631027521) (2498061853089392331199142795903614493054343243199209399758302992292289760619754406995458493761) := rfl
  have hBridge3 : q11EdgeS003G037082F02LogY = N3.frac (-76930849591) (472824964297) := rfl
  have hInt4 : (472824964297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (472824964297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (223563446862459324704209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-76930849591 : Int) * (-76930849591 : Int) * (223563446862459324704209 : Int) = (5918355618793064867281 : Int) * 472824964297 * 472824964297 := rfl
  have hBridge8 : (q11EdgeS003G037082F02LogY * q11EdgeS003G037082F02LogY) = N3.frac (5918355618793064867281) (223563446862459324704209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G037082F02LogY ^ 2) = (q11EdgeS003G037082F02LogY * q11EdgeS003G037082F02LogY) := pow_two q11EdgeS003G037082F02LogY
  have hBridge10 : (q11EdgeS003G037082F02LogY ^ 2) = N3.frac (5918355618793064867281) (223563446862459324704209) := hBridge9.trans hBridge8
  have hInt11 : (2498061853089392331199142795903614493054343243199209399758302992292289760619754406995458493761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (223563446862459324704209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (558475318352287034493675936737311429218690514713171345218421521269039552428647620156987494154779295201035107996940049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1226886051533866058562857818909342462633845128219811170000082151247629256760463631027521 : Int) * (5918355618793064867281 : Int) * (558475318352287034493675936737311429218690514713171345218421521269039552428647620156987494154779295201035107996940049 : Int) = (7261147956714293928583622190888317006164383203841337865179492233628928800967752476055037784511846295523440401 : Int) * 2498061853089392331199142795903614493054343243199209399758302992292289760619754406995458493761 * 223563446862459324704209 := rfl
  have hBridge15 : (q11EdgeS003G037082F02LogP4 * (q11EdgeS003G037082F02LogY ^ 2)) = N3.frac (7261147956714293928583622190888317006164383203841337865179492233628928800967752476055037784511846295523440401) (558475318352287034493675936737311429218690514713171345218421521269039552428647620156987494154779295201035107996940049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (558475318352287034493675936737311429218690514713171345218421521269039552428647620156987494154779295201035107996940049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (558475318352287034493675936737311429218690514713171345218421521269039552428647620156987494154779295201035107996940049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7261147956714293928583622190888317006164383203841337865179492233628928800967752476055037784511846295523440401 : Int) * 558475318352287034493675936737311429218690514713171345218421521269039552428647620156987494154779295201035107996940049 = (7261147956714293928583622190888317006164383203841337865179492233628928800967752476055037784511846295523440401 : Int) * 558475318352287034493675936737311429218690514713171345218421521269039552428647620156987494154779295201035107996940049 := rfl
  have hBridge19 : (q11EdgeS003G037082F02LogP4 * (q11EdgeS003G037082F02LogY ^ 2)) = q11EdgeS003G037082F02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G037082F02LogY ^ 2) 4 q11EdgeS003G037082F02LogP4 q11EdgeS003G037082F02LogP5 q11EdgeS003G037082F02LogP4_exact hBridge19
theorem q11EdgeS003G037082F02LogP6_exact : (q11EdgeS003G037082F02LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G037082F02LogP6 := by
  have hBridge1 : q11EdgeS003G037082F02LogP6 = N3.frac (42974055808507823633735497023541133789125007539946432959444830622715193176035398368035432430951406581688969407678091584043578419681) (124854667158446577342608672709197470838600957632061301268884578944366912876913006670218244063177036632911580090302230847382495096484030966241) := rfl
  have hBridge2 : q11EdgeS003G037082F02LogP5 = N3.frac (7261147956714293928583622190888317006164383203841337865179492233628928800967752476055037784511846295523440401) (558475318352287034493675936737311429218690514713171345218421521269039552428647620156987494154779295201035107996940049) := rfl
  have hBridge3 : q11EdgeS003G037082F02LogY = N3.frac (-76930849591) (472824964297) := rfl
  have hInt4 : (472824964297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (472824964297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (223563446862459324704209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-76930849591 : Int) * (-76930849591 : Int) * (223563446862459324704209 : Int) = (5918355618793064867281 : Int) * 472824964297 * 472824964297 := rfl
  have hBridge8 : (q11EdgeS003G037082F02LogY * q11EdgeS003G037082F02LogY) = N3.frac (5918355618793064867281) (223563446862459324704209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G037082F02LogY ^ 2) = (q11EdgeS003G037082F02LogY * q11EdgeS003G037082F02LogY) := pow_two q11EdgeS003G037082F02LogY
  have hBridge10 : (q11EdgeS003G037082F02LogY ^ 2) = N3.frac (5918355618793064867281) (223563446862459324704209) := hBridge9.trans hBridge8
  have hInt11 : (558475318352287034493675936737311429218690514713171345218421521269039552428647620156987494154779295201035107996940049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (223563446862459324704209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (124854667158446577342608672709197470838600957632061301268884578944366912876913006670218244063177036632911580090302230847382495096484030966241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7261147956714293928583622190888317006164383203841337865179492233628928800967752476055037784511846295523440401 : Int) * (5918355618793064867281 : Int) * (124854667158446577342608672709197470838600957632061301268884578944366912876913006670218244063177036632911580090302230847382495096484030966241 : Int) = (42974055808507823633735497023541133789125007539946432959444830622715193176035398368035432430951406581688969407678091584043578419681 : Int) * 558475318352287034493675936737311429218690514713171345218421521269039552428647620156987494154779295201035107996940049 * 223563446862459324704209 := rfl
  have hBridge15 : (q11EdgeS003G037082F02LogP5 * (q11EdgeS003G037082F02LogY ^ 2)) = N3.frac (42974055808507823633735497023541133789125007539946432959444830622715193176035398368035432430951406581688969407678091584043578419681) (124854667158446577342608672709197470838600957632061301268884578944366912876913006670218244063177036632911580090302230847382495096484030966241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (124854667158446577342608672709197470838600957632061301268884578944366912876913006670218244063177036632911580090302230847382495096484030966241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (124854667158446577342608672709197470838600957632061301268884578944366912876913006670218244063177036632911580090302230847382495096484030966241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (42974055808507823633735497023541133789125007539946432959444830622715193176035398368035432430951406581688969407678091584043578419681 : Int) * 124854667158446577342608672709197470838600957632061301268884578944366912876913006670218244063177036632911580090302230847382495096484030966241 = (42974055808507823633735497023541133789125007539946432959444830622715193176035398368035432430951406581688969407678091584043578419681 : Int) * 124854667158446577342608672709197470838600957632061301268884578944366912876913006670218244063177036632911580090302230847382495096484030966241 := rfl
  have hBridge19 : (q11EdgeS003G037082F02LogP5 * (q11EdgeS003G037082F02LogY ^ 2)) = q11EdgeS003G037082F02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G037082F02LogY ^ 2) 5 q11EdgeS003G037082F02LogP5 q11EdgeS003G037082F02LogP6 q11EdgeS003G037082F02LogP5_exact hBridge19
def q11EdgeS003G037082F02LogPositive : QI := ⟨((3449617111655 : Rat) / 1099511627776), ((3449617111911 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G037082F02LogPositive_exact : logPos q11EdgeS003G037082F02LogArgument q11EdgeS003G037082F02LogK = q11EdgeS003G037082F02LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G037082F02LogArgument q11EdgeS003G037082F02LogK q11EdgeS003G037082F02LogDown q11EdgeS003G037082F02LogUp q11EdgeS003G037082F02LogY q11EdgeS003G037082F02LogH0 q11EdgeS003G037082F02LogP6 q11EdgeS003G037082F02LogPositive
    q11EdgeS003G037082F02LogDown_exact q11EdgeS003G037082F02LogUp_exact q11EdgeS003G037082F02LogY_exact q11EdgeS003G037082F02LogH0_exact q11EdgeS003G037082F02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G037082F02LogDown = N3.frac (197947057353) (274877906944) := rfl
  have hBridge5 : q11EdgeS003G037082F02LogUp = N3.frac (791788229413) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G037082F02LogY = N3.frac (-76930849591) (472824964297) := rfl
  have hBridge7 : q11EdgeS003G037082F02LogH0 = N3.frac (278924206853819208060534660307213683830505600751537580750229326902183474860623887532434222399007566237742348339909154676) (276445282584382082074369588684969157463251804783019815883118653028174578452180571977708809606615751124512378458485324255) := rfl
  have hBridge8 : q11EdgeS003G037082F02LogP6 = N3.frac (42974055808507823633735497023541133789125007539946432959444830622715193176035398368035432430951406581688969407678091584043578419681) (124854667158446577342608672709197470838600957632061301268884578944366912876913006670218244063177036632911580090302230847382495096484030966241) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (197947057353 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 197947057352 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G037082F02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (472824964297 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 472824964296 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-76930849591 : Int) * 1 < (0 : Int) * 472824964297 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 76930849590 rfl
  have hBridge16 : q11EdgeS003G037082F02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G037082F02LogY) = N3.frac (76930849591) (472824964297) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-76930849591) (472824964297))
  have hInt18 : (472824964297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (276445282584382082074369588684969157463251804783019815883118653028174578452180571977708809606615751124512378458485324255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (130710230868034533846620324468753117058108205686052158276779090643061375991735304467157206582110463140445402946167875337568843123735 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-76930849591 : Int) * (278924206853819208060534660307213683830505600751537580750229326902183474860623887532434222399007566237742348339909154676 : Int) * (130710230868034533846620324468753117058108205686052158276779090643061375991735304467157206582110463140445402946167875337568843123735 : Int) = (-21457876204760136819211726775136533763061655108899634186679909286669046873988385980179397297479094265906726347548679720983310337516 : Int) * 472824964297 * 276445282584382082074369588684969157463251804783019815883118653028174578452180571977708809606615751124512378458485324255 := rfl
  have hBridge22 : (q11EdgeS003G037082F02LogY * q11EdgeS003G037082F02LogH0) = N3.frac (-21457876204760136819211726775136533763061655108899634186679909286669046873988385980179397297479094265906726347548679720983310337516) (130710230868034533846620324468753117058108205686052158276779090643061375991735304467157206582110463140445402946167875337568843123735) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (130710230868034533846620324468753117058108205686052158276779090643061375991735304467157206582110463140445402946167875337568843123735 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (130710230868034533846620324468753117058108205686052158276779090643061375991735304467157206582110463140445402946167875337568843123735 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-21457876204760136819211726775136533763061655108899634186679909286669046873988385980179397297479094265906726347548679720983310337516 : Int) * (130710230868034533846620324468753117058108205686052158276779090643061375991735304467157206582110463140445402946167875337568843123735 : Int) = (-42915752409520273638423453550273067526123310217799268373359818573338093747976771960358794594958188531813452695097359441966620675032 : Int) * 1 * 130710230868034533846620324468753117058108205686052158276779090643061375991735304467157206582110463140445402946167875337568843123735 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G037082F02LogY * q11EdgeS003G037082F02LogH0)) = N3.frac (-42915752409520273638423453550273067526123310217799268373359818573338093747976771960358794594958188531813452695097359441966620675032) (130710230868034533846620324468753117058108205686052158276779090643061375991735304467157206582110463140445402946167875337568843123735) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (472824964297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (124854667158446577342608672709197470838600957632061301268884578944366912876913006670218244063177036632911580090302230847382495096484030966241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (59034403541506321374000794810568852412784196441809394434975711836384163530294501934420864102369714558346678951355008336353080299897839511843543237297577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (76930849591 : Int) * (42974055808507823633735497023541133789125007539946432959444830622715193176035398368035432430951406581688969407678091584043578419681 : Int) * (59034403541506321374000794810568852412784196441809394434975711836384163530294501934420864102369714558346678951355008336353080299897839511843543237297577 : Int) = (3306030623719555278113660594995671149732783866552359958200015267498573394256088817543100714504166152765801560245883624197979466993892485200471 : Int) * 472824964297 * 124854667158446577342608672709197470838600957632061301268884578944366912876913006670218244063177036632911580090302230847382495096484030966241 := rfl
  have hBridge32 : ((-q11EdgeS003G037082F02LogY) * q11EdgeS003G037082F02LogP6) = N3.frac (3306030623719555278113660594995671149732783866552359958200015267498573394256088817543100714504166152765801560245883624197979466993892485200471) (59034403541506321374000794810568852412784196441809394434975711836384163530294501934420864102369714558346678951355008336353080299897839511843543237297577) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (472824964297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (472824964297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (223563446862459324704209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-76930849591 : Int) * (-76930849591 : Int) * (223563446862459324704209 : Int) = (5918355618793064867281 : Int) * 472824964297 * 472824964297 := rfl
  have hBridge37 : (q11EdgeS003G037082F02LogY * q11EdgeS003G037082F02LogY) = N3.frac (5918355618793064867281) (223563446862459324704209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G037082F02LogY ^ 2) = (q11EdgeS003G037082F02LogY * q11EdgeS003G037082F02LogY) := pow_two q11EdgeS003G037082F02LogY
  have hBridge39 : (q11EdgeS003G037082F02LogY ^ 2) = N3.frac (5918355618793064867281) (223563446862459324704209) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (223563446862459324704209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (223563446862459324704209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 223563446862459324704209 - (5918355618793064867281 : Int) * 1) * (223563446862459324704209 : Int) = (217645091243666259836928 : Int) * 1 * 223563446862459324704209 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G037082F02LogY ^ 2)) = N3.frac (217645091243666259836928) (223563446862459324704209) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (59034403541506321374000794810568852412784196441809394434975711836384163530294501934420864102369714558346678951355008336353080299897839511843543237297577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (223563446862459324704209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (57471596209604157956011333750683958421206266786889818724903496211113636373719770015518716326501940428477504996550795866603679488574097099644845040861184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (217645091243666259836928 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (3306030623719555278113660594995671149732783866552359958200015267498573394256088817543100714504166152765801560245883624197979466993892485200471 : Int) * 223563446862459324704209 * (57471596209604157956011333750683958421206266786889818724903496211113636373719770015518716326501940428477504996550795866603679488574097099644845040861184 : Int) = (3306030623719555278113660594995671149732783866552359958200015267498573394256088817543100714504166152765801560245883624197979466993892485200471 : Int) * 59034403541506321374000794810568852412784196441809394434975711836384163530294501934420864102369714558346678951355008336353080299897839511843543237297577 * (217645091243666259836928 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G037082F02LogY) * q11EdgeS003G037082F02LogP6) / ((1 : Rat) - (q11EdgeS003G037082F02LogY ^ 2))) = N3.frac (3306030623719555278113660594995671149732783866552359958200015267498573394256088817543100714504166152765801560245883624197979466993892485200471) (57471596209604157956011333750683958421206266786889818724903496211113636373719770015518716326501940428477504996550795866603679488574097099644845040861184) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (57471596209604157956011333750683958421206266786889818724903496211113636373719770015518716326501940428477504996550795866603679488574097099644845040861184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (28735798104802078978005666875341979210603133393444909362451748105556818186859885007759358163250970214238752498275397933301839744287048549822422520430592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (3306030623719555278113660594995671149732783866552359958200015267498573394256088817543100714504166152765801560245883624197979466993892485200471 : Int) * (28735798104802078978005666875341979210603133393444909362451748105556818186859885007759358163250970214238752498275397933301839744287048549822422520430592 : Int) = (3306030623719555278113660594995671149732783866552359958200015267498573394256088817543100714504166152765801560245883624197979466993892485200471 : Int) * 1 * 57471596209604157956011333750683958421206266786889818724903496211113636373719770015518716326501940428477504996550795866603679488574097099644845040861184 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G037082F02LogY) * q11EdgeS003G037082F02LogP6) / ((1 : Rat) - (q11EdgeS003G037082F02LogY ^ 2)))) = N3.frac (3306030623719555278113660594995671149732783866552359958200015267498573394256088817543100714504166152765801560245883624197979466993892485200471) (28735798104802078978005666875341979210603133393444909362451748105556818186859885007759358163250970214238752498275397933301839744287048549822422520430592) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge61 : (q11EdgeS003G037082F02LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS003G037082F02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS003G037082F02LogK : Rat) = N3.frac (5) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G037082F02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((791788229413 : Int) * 274877906944 - (197947057353 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge71 : (q11EdgeS003G037082F02LogUp - q11EdgeS003G037082F02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (791788229412 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (197947057353 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 274877906944 * (791788229412 : Int) = (1 : Int) * 1099511627776 * (197947057353 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G037082F02LogUp - q11EdgeS003G037082F02LogDown) / q11EdgeS003G037082F02LogDown) = N3.frac (1) (791788229412) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (130710230868034533846620324468753117058108205686052158276779090643061375991735304467157206582110463140445402946167875337568843123735 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (28735798104802078978005666875341979210603133393444909362451748105556818186859885007759358163250970214238752498275397933301839744287048549822422520430592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (4741406687292343031370935034431426569749517009918410044804538437416875000831881026280294096936410085349394162215440658994803557807363010720699715871047680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-42915752409520273638423453550273067526123310217799268373359818573338093747976771960358794594958188531813452695097359441966620675032 : Int) * 28735798104802078978005666875341979210603133393444909362451748105556818186859885007759358163250970214238752498275397933301839744287048549822422520430592 - (3306030623719555278113660594995671149732783866552359958200015267498573394256088817543100714504166152765801560245883624197979466993892485200471 : Int) * 130710230868034533846620324468753117058108205686052158276779090643061375991735304467157206582110463140445402946167875337568843123735) * (4741406687292343031370935034431426569749517009918410044804538437416875000831881026280294096936410085349394162215440658994803557807363010720699715871047680 : Int) = (-1556733808705600069596228210756987334288623015546232874118518126531930506038636657369926523070180061917144516969942818315228286156766274339882602324941331 : Int) * 130710230868034533846620324468753117058108205686052158276779090643061375991735304467157206582110463140445402946167875337568843123735 * 28735798104802078978005666875341979210603133393444909362451748105556818186859885007759358163250970214238752498275397933301839744287048549822422520430592 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G037082F02LogY * q11EdgeS003G037082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS003G037082F02LogY) * q11EdgeS003G037082F02LogP6) / ((1 : Rat) - (q11EdgeS003G037082F02LogY ^ 2))))) = N3.frac (-1556733808705600069596228210756987334288623015546232874118518126531930506038636657369926523070180061917144516969942818315228286156766274339882602324941331) (4741406687292343031370935034431426569749517009918410044804538437416875000831881026280294096936410085349394162215440658994803557807363010720699715871047680) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G037082F02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (4741406687292343031370935034431426569749517009918410044804538437416875000831881026280294096936410085349394162215440658994803557807363010720699715871047680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (90435155626150951983851147354725390810957279394500924011317032574021816269528980756383783282020761210430033916767895870109625965258846487440103833600000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-1556733808705600069596228210756987334288623015546232874118518126531930506038636657369926523070180061917144516969942818315228286156766274339882602324941331 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 4741406687292343031370935034431426569749517009918410044804538437416875000831881026280294096936410085349394162215440658994803557807363010720699715871047680) * (90435155626150951983851147354725390810957279394500924011317032574021816269528980756383783282020761210430033916767895870109625965258846487440103833600000000000000000000 : Int) = (283732024711955817075339650303254196061757766527637444698458157945011653772034684996197337332414061000717135607554681233574149468673235094162233575503594151277559170681 : Int) * 4741406687292343031370935034431426569749517009918410044804538437416875000831881026280294096936410085349394162215440658994803557807363010720699715871047680 * 200000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G037082F02LogY * q11EdgeS003G037082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS003G037082F02LogY) * q11EdgeS003G037082F02LogP6) / ((1 : Rat) - (q11EdgeS003G037082F02LogY ^ 2))))) + ((q11EdgeS003G037082F02LogK : Rat) * L2.lo)) = N3.frac (283732024711955817075339650303254196061757766527637444698458157945011653772034684996197337332414061000717135607554681233574149468673235094162233575503594151277559170681) (90435155626150951983851147354725390810957279394500924011317032574021816269528980756383783282020761210430033916767895870109625965258846487440103833600000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (130710230868034533846620324468753117058108205686052158276779090643061375991735304467157206582110463140445402946167875337568843123735 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (28735798104802078978005666875341979210603133393444909362451748105556818186859885007759358163250970214238752498275397933301839744287048549822422520430592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (4741406687292343031370935034431426569749517009918410044804538437416875000831881026280294096936410085349394162215440658994803557807363010720699715871047680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-42915752409520273638423453550273067526123310217799268373359818573338093747976771960358794594958188531813452695097359441966620675032 : Int) * 28735798104802078978005666875341979210603133393444909362451748105556818186859885007759358163250970214238752498275397933301839744287048549822422520430592 + (3306030623719555278113660594995671149732783866552359958200015267498573394256088817543100714504166152765801560245883624197979466993892485200471 : Int) * 130710230868034533846620324468753117058108205686052158276779090643061375991735304467157206582110463140445402946167875337568843123735) * (4741406687292343031370935034431426569749517009918410044804538437416875000831881026280294096936410085349394162215440658994803557807363010720699715871047680 : Int) = (-1556733807614609963768774968979479337940051536134414198156239340325925467764107437265417213280956826130769686557228303434086690171433050231898082208785901 : Int) * 130710230868034533846620324468753117058108205686052158276779090643061375991735304467157206582110463140445402946167875337568843123735 * 28735798104802078978005666875341979210603133393444909362451748105556818186859885007759358163250970214238752498275397933301839744287048549822422520430592 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G037082F02LogY * q11EdgeS003G037082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G037082F02LogY) * q11EdgeS003G037082F02LogP6) / ((1 : Rat) - (q11EdgeS003G037082F02LogY ^ 2))))) = N3.frac (-1556733807614609963768774968979479337940051536134414198156239340325925467764107437265417213280956826130769686557228303434086690171433050231898082208785901) (4741406687292343031370935034431426569749517009918410044804538437416875000831881026280294096936410085349394162215440658994803557807363010720699715871047680) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (4741406687292343031370935034431426569749517009918410044804538437416875000831881026280294096936410085349394162215440658994803557807363010720699715871047680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (791788229412 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (4741406687292343031370935034431426569749517009918410044804538437416875000831881026280294096936410085349394162215440658994803557807363010720699715871047680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-1556733807614609963768774968979479337940051536134414198156239340325925467764107437265417213280956826130769686557228303434086690171433050231898082208785901 : Int) * 791788229412 + (1 : Int) * 4741406687292343031370935034431426569749517009918410044804538437416875000831881026280294096936410085349394162215440658994803557807363010720699715871047680) * (4741406687292343031370935034431426569749517009918410044804538437416875000831881026280294096936410085349394162215440658994803557807363010720699715871047680 : Int) = (-1556733807608621737989246243489667717953681368543346097089030430852336327385136042927227744491889701774920295860186954521795137391692643390671454940833261 : Int) * 4741406687292343031370935034431426569749517009918410044804538437416875000831881026280294096936410085349394162215440658994803557807363010720699715871047680 * 791788229412 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G037082F02LogY * q11EdgeS003G037082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G037082F02LogY) * q11EdgeS003G037082F02LogP6) / ((1 : Rat) - (q11EdgeS003G037082F02LogY ^ 2))))) + ((q11EdgeS003G037082F02LogUp - q11EdgeS003G037082F02LogDown) / q11EdgeS003G037082F02LogDown)) = N3.frac (-1556733807608621737989246243489667717953681368543346097089030430852336327385136042927227744491889701774920295860186954521795137391692643390671454940833261) (4741406687292343031370935034431426569749517009918410044804538437416875000831881026280294096936410085349394162215440658994803557807363010720699715871047680) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G037082F02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (4741406687292343031370935034431426569749517009918410044804538437416875000831881026280294096936410085349394162215440658994803557807363010720699715871047680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (90435155626150951983851147354725390810957279394500924011317032574021816269528980756383783282020761210430033916767895870109625965258846487440103833600000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-1556733807608621737989246243489667717953681368543346097089030430852336327385136042927227744491889701774920295860186954521795137391692643390671454940833261 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 4741406687292343031370935034431426569749517009918410044804538437416875000831881026280294096936410085349394162215440658994803557807363010720699715871047680) * (90435155626150951983851147354725390810957279394500924011317032574021816269528980756383783282020761210430033916767895870109625965258846487440103833600000000000000000000 : Int) = (283732024732879018285946969194851587790956152189240302476592223205501808589187152850311548483202363713608250635829940522746896500383875700931512391214518014757240158599 : Int) * 4741406687292343031370935034431426569749517009918410044804538437416875000831881026280294096936410085349394162215440658994803557807363010720699715871047680 * 100000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G037082F02LogY * q11EdgeS003G037082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G037082F02LogY) * q11EdgeS003G037082F02LogP6) / ((1 : Rat) - (q11EdgeS003G037082F02LogY ^ 2))))) + ((q11EdgeS003G037082F02LogUp - q11EdgeS003G037082F02LogDown) / q11EdgeS003G037082F02LogDown)) + ((q11EdgeS003G037082F02LogK : Rat) * L2.hi)) = N3.frac (283732024732879018285946969194851587790956152189240302476592223205501808589187152850311548483202363713608250635829940522746896500383875700931512391214518014757240158599) (90435155626150951983851147354725390810957279394500924011317032574021816269528980756383783282020761210430033916767895870109625965258846487440103833600000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (90435155626150951983851147354725390810957279394500924011317032574021816269528980756383783282020761210430033916767895870109625965258846487440103833600000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (3449617111655 : Int) * 90435155626150951983851147354725390810957279394500924011317032574021816269528980756383783282020761210430033916767895870109625965258846487440103833600000000000000000000 ≤ (283732024711955817075339650303254196061757766527637444698458157945011653772034684996197337332414061000717135607554681233574149468673235094162233575503594151277559170681 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 69527993537607391740036776780002228157689333822812279043582711529937343547635052473623240060942014774022661576541774207020842986072852349352663601662273735622924435456 rfl
  have hInt115 : (283732024711955817075339650303254196061757766527637444698458157945011653772034684996197337332414061000717135607554681233574149468673235094162233575503594151277559170681 : Int) * 1099511627776 < ((3449617111655 : Int)+1) * 90435155626150951983851147354725390810957279394500924011317032574021816269528980756383783282020761210430033916767895870109625965258846487440103833600000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 20907162088543560243814370574723162653267945571688644967734321044084472721893928282760543221078746436407372340226121663088782979185994138087440231937726264377075564543 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G037082F02LogY * q11EdgeS003G037082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS003G037082F02LogY) * q11EdgeS003G037082F02LogP6) / ((1 : Rat) - (q11EdgeS003G037082F02LogY ^ 2))))) + ((q11EdgeS003G037082F02LogK : Rat) * L2.lo))) = N3.frac (3449617111655) 1099511627776 := root129_rdn_cert (3449617111655 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (90435155626150951983851147354725390810957279394500924011317032574021816269528980756383783282020761210430033916767895870109625965258846487440103833600000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((3449617111911 : Int)-1) * 90435155626150951983851147354725390810957279394500924011317032574021816269528980756383783282020761210430033916767895870109625965258846487440103833600000000000000000000 < (283732024732879018285946969194851587790956152189240302476592223205501808589187152850311548483202363713608250635829940522746896500383875700931512391214518014757240158599 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13866330228741627897358470331863977783959945114685410675482987783931770270374960613175404576794569900950619627520108622704965213681073184037605833009116262542893645823 rfl
  have hInt119 : (283732024732879018285946969194851587790956152189240302476592223205501808589187152850311548483202363713608250635829940522746896500383875700931512391214518014757240158599 : Int) * 1099511627776 ≤ (3449617111911 : Int) * 90435155626150951983851147354725390810957279394500924011317032574021816269528980756383783282020761210430033916767895870109625965258846487440103833600000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 76568825397409324086492677022861413026997334279815513335834044790090045999154020143208378705226191309479414289247787247404660751577773303402498000590883737457106354176 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G037082F02LogY * q11EdgeS003G037082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G037082F02LogY) * q11EdgeS003G037082F02LogP6) / ((1 : Rat) - (q11EdgeS003G037082F02LogY ^ 2))))) + ((q11EdgeS003G037082F02LogUp - q11EdgeS003G037082F02LogDown) / q11EdgeS003G037082F02LogDown)) + ((q11EdgeS003G037082F02LogK : Rat) * L2.hi))) = N3.frac (3449617111911) 1099511627776 := root129_rup_cert (3449617111911 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G037082F02LogPositive.lo = N3.frac (3449617111655) (1099511627776) := rfl
  have hBridge122 : q11EdgeS003G037082F02LogPositive.hi = N3.frac (3449617111911) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (3449617111655 : Int) * 1099511627776 = (3449617111655 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G037082F02LogY * q11EdgeS003G037082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS003G037082F02LogY) * q11EdgeS003G037082F02LogP6) / ((1 : Rat) - (q11EdgeS003G037082F02LogY ^ 2))))) + ((q11EdgeS003G037082F02LogK : Rat) * L2.lo))) = q11EdgeS003G037082F02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (3449617111911 : Int) * 1099511627776 = (3449617111911 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G037082F02LogY * q11EdgeS003G037082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G037082F02LogY) * q11EdgeS003G037082F02LogP6) / ((1 : Rat) - (q11EdgeS003G037082F02LogY ^ 2))))) + ((q11EdgeS003G037082F02LogUp - q11EdgeS003G037082F02LogDown) / q11EdgeS003G037082F02LogDown)) + ((q11EdgeS003G037082F02LogK : Rat) * L2.hi))) = q11EdgeS003G037082F02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G037082F02LogValue : QI := ⟨((3449617111655 : Rat) / 1099511627776), ((3449617111911 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G037082F02LogValue_exact : logI q11EdgeS003G037082F02LogArgument = q11EdgeS003G037082F02LogValue := by
  refine q11LogI082_exact q11EdgeS003G037082F02LogArgument q11EdgeS003G037082F02LogK q11EdgeS003G037082F02LogPositive q11EdgeS003G037082F02LogValue q11EdgeS003G037082F02LogK_exact q11EdgeS003G037082F02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G037082F02LogArgument = N3.frac (641058980725629152529209061721672161645439001) (27818825840013550286627689322685000025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (27818825840013550286627689322685000025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27818825840013550286627689322685000024999999 rfl
  have hInt7 : (0 : Int) * 27818825840013550286627689322685000025000000 < (641058980725629152529209061721672161645439001 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 641058980725629152529209061721672161645439000 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G037082F02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G037082F02LogPositive.lo = N3.frac (3449617111655) (1099511627776) := rfl
  have hBridge10 : q11EdgeS003G037082F02LogPositive.hi = N3.frac (3449617111911) (1099511627776) := rfl
  have hBridge11 : q11EdgeS003G037082F02LogValue.lo = N3.frac (3449617111655) (1099511627776) := rfl
  have hBridge12 : q11EdgeS003G037082F02LogValue.hi = N3.frac (3449617111911) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3449617111655 : Int) * 1099511627776 = (3449617111655 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS003G037082F02LogPositive.lo = q11EdgeS003G037082F02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3449617111911 : Int) * 1099511627776 = (3449617111911 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS003G037082F02LogPositive.hi = q11EdgeS003G037082F02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G037082F02AtanMagnitude : Rat := ((25176680531542607594501 : Rat) / 2682114490150000000000)
def q11EdgeS003G037082F02AtanReduced : Rat := ((2682114490150000000000 : Rat) / 25176680531542607594501)
def q11EdgeS003G037082F02AtanRatio : Rat := ((2682114490150000000000 : Rat) / 25176680531542607594501)
def q11EdgeS003G037082F02AtanDown : Rat := ((117132839067 : Rat) / 1099511627776)
def q11EdgeS003G037082F02AtanUp : Rat := ((29283209767 : Rat) / 274877906944)
def q11EdgeS003G037082F02AtanIndex : Nat := 0
theorem q11EdgeS003G037082F02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G037082F02AtanArgument = q11EdgeS003G037082F02AtanMagnitude := by
  have hBridge1 : q11EdgeS003G037082F02AtanArgument = N3.frac (25176680531542607594501) (2682114490150000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (2682114490150000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2682114490149999999999 rfl
  have hInt5 : (0 : Int) * 2682114490150000000000 ≤ (25176680531542607594501 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 25176680531542607594501 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G037082F02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G037082F02AtanMagnitude = N3.frac (25176680531542607594501) (2682114490150000000000) := rfl
  have hInt8 : (2682114490150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2682114490150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (25176680531542607594501 : Int) * 2682114490150000000000 = (25176680531542607594501 : Int) * 2682114490150000000000 := rfl
  have hBridge11 : q11EdgeS003G037082F02AtanArgument = q11EdgeS003G037082F02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G037082F02AtanReduced_exact : q11AtanPArg082 q11EdgeS003G037082F02AtanMagnitude = q11EdgeS003G037082F02AtanReduced := by
  have hBridge1 : q11EdgeS003G037082F02AtanMagnitude = N3.frac (25176680531542607594501) (2682114490150000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (2682114490150000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2682114490149999999999 rfl
  have hInt5 : (1 : Int) * 2682114490150000000000 < (25176680531542607594501 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22494566041392607594500 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G037082F02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2682114490150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (25176680531542607594501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (25176680531542607594501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 2682114490150000000000 * (25176680531542607594501 : Int) = (2682114490150000000000 : Int) * 1 * (25176680531542607594501 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G037082F02AtanMagnitude) = N3.frac (2682114490150000000000) (25176680531542607594501) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G037082F02AtanReduced = N3.frac (2682114490150000000000) (25176680531542607594501) := rfl
  have hInt14 : (25176680531542607594501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (25176680531542607594501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2682114490150000000000 : Int) * 25176680531542607594501 = (2682114490150000000000 : Int) * 25176680531542607594501 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G037082F02AtanMagnitude) = q11EdgeS003G037082F02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G037082F02AtanIndex_exact : atIdx q11EdgeS003G037082F02AtanReduced = q11EdgeS003G037082F02AtanIndex := by
  have hBridge1 : q11EdgeS003G037082F02AtanReduced = N3.frac (2682114490150000000000) (25176680531542607594501) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (25176680531542607594501 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25176680531542607594500 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (2682114490150000000000 : Int) * 8 < (1 : Int) * 25176680531542607594501 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3719764610342607594500 rfl
  have hBridge13 : q11EdgeS003G037082F02AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS003G037082F02AtanIndex]
theorem q11EdgeS003G037082F02AtanRatio_exact : (q11EdgeS003G037082F02AtanReduced - (q11EdgeS003G037082F02AtanIndex : Rat) / 4) / (1 + q11EdgeS003G037082F02AtanReduced * ((q11EdgeS003G037082F02AtanIndex : Rat) / 4)) = q11EdgeS003G037082F02AtanRatio := by
  have hBridge1 : q11EdgeS003G037082F02AtanReduced = N3.frac (2682114490150000000000) (25176680531542607594501) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS003G037082F02AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS003G037082F02AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS003G037082F02AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G037082F02AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (25176680531542607594501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (25176680531542607594501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((2682114490150000000000 : Int) * 1 - (0 : Int) * 25176680531542607594501) * (25176680531542607594501 : Int) = (2682114490150000000000 : Int) * 25176680531542607594501 * 1 := rfl
  have hBridge16 : (q11EdgeS003G037082F02AtanReduced - ((q11EdgeS003G037082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (2682114490150000000000) (25176680531542607594501) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (25176680531542607594501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2682114490150000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 25176680531542607594501 * 1 := rfl
  have hBridge22 : (q11EdgeS003G037082F02AtanReduced * ((q11EdgeS003G037082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G037082F02AtanReduced * ((q11EdgeS003G037082F02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (25176680531542607594501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (25176680531542607594501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (2682114490150000000000 : Int) * 1 * (25176680531542607594501 : Int) = (2682114490150000000000 : Int) * 25176680531542607594501 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G037082F02AtanReduced - ((q11EdgeS003G037082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G037082F02AtanReduced * ((q11EdgeS003G037082F02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (2682114490150000000000) (25176680531542607594501) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G037082F02AtanRatio = N3.frac (2682114490150000000000) (25176680531542607594501) := rfl
  have hInt35 : (25176680531542607594501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (25176680531542607594501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (2682114490150000000000 : Int) * 25176680531542607594501 = (2682114490150000000000 : Int) * 25176680531542607594501 := rfl
  have hBridge38 : ((q11EdgeS003G037082F02AtanReduced - ((q11EdgeS003G037082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G037082F02AtanReduced * ((q11EdgeS003G037082F02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G037082F02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G037082F02AtanDown_exact : rdn q11EdgeS003G037082F02AtanRatio = q11EdgeS003G037082F02AtanDown := by
  have hBridge1 : q11EdgeS003G037082F02AtanRatio = N3.frac (2682114490150000000000) (25176680531542607594501) := rfl
  have hInt2 : 0 < (25176680531542607594501 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (117132839067 : Int) * 25176680531542607594501 ≤ (2682114490150000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3970545786182372829433 rfl
  have hInt4 : (2682114490150000000000 : Int) * 1099511627776 < ((117132839067 : Int)+1) * 25176680531542607594501 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21206134745360234765067 rfl
  have hBridge5 : (rdn q11EdgeS003G037082F02AtanRatio) = N3.frac (117132839067) 1099511627776 := root129_rdn_cert (117132839067 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G037082F02AtanDown = N3.frac (117132839067) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (117132839067 : Int) * 1099511627776 = (117132839067 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G037082F02AtanRatio) = q11EdgeS003G037082F02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G037082F02AtanUp_exact : rup q11EdgeS003G037082F02AtanRatio = q11EdgeS003G037082F02AtanUp := by
  have hBridge1 : q11EdgeS003G037082F02AtanRatio = N3.frac (2682114490150000000000) (25176680531542607594501) := rfl
  have hInt2 : 0 < (25176680531542607594501 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((117132839068 : Int)-1) * 25176680531542607594501 < (2682114490150000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3970545786182372829432 rfl
  have hInt4 : (2682114490150000000000 : Int) * 1099511627776 ≤ (117132839068 : Int) * 25176680531542607594501 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 21206134745360234765068 rfl
  have hBridge5 : (rup q11EdgeS003G037082F02AtanRatio) = N3.frac (117132839068) 1099511627776 := root129_rup_cert (117132839068 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G037082F02AtanUp = N3.frac (29283209767) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (117132839068 : Int) * 274877906944 = (29283209767 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G037082F02AtanRatio) = q11EdgeS003G037082F02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G037082F02AtanH0 : Rat := ((990430675437809216940746740075535791741451517025092750438822828688431301007868825986397668241372580072753182884655809239477 : Rat) / (385 * 2 ^ 400))
def q11EdgeS003G037082F02AtanH1 : Rat := ((816800260438191211576956556253762200432469173409760192367445040763477577961414521459672228224647241 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS003G037082F02AtanH2 : Rat := ((134954011183972562824433845222136971849131820363159297781798269053531082757 : Rat) / (385 * 2 ^ 240))
def q11EdgeS003G037082F02AtanH3 : Rat := ((15935928244957583073122749484862499955410725981591 : Rat) / (77 * 2 ^ 160))
def q11EdgeS003G037082F02AtanH4 : Rat := ((13174703097869859428893535 : Rat) / (99 * 2 ^ 80))
def q11EdgeS003G037082F02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G037082F02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G037082F02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G037082F02AtanP1 : Rat := ((13720101987895721430489 : Rat) / (1 * 2 ^ 80))
def q11EdgeS003G037082F02AtanP2 : Rat := ((188241198558260126926303539444323260458779121 : Rat) / (1 * 2 ^ 160))
def q11EdgeS003G037082F02AtanP3 : Rat := ((2582688442543057978354018039392591754722907016654887591680606020169 : Rat) / (1 * 2 ^ 240))
def q11EdgeS003G037082F02AtanP4 : Rat := ((35434748834650314488133241269051867842959216632832554234653378587938507535787201865532641 : Rat) / (1 * 2 ^ 320))
def q11EdgeS003G037082F02AtanP5 : Rat := ((486168367926871378174003176879673362282993460873122185122400701183709770319433624775987513413151173620442091449 : Rat) / (1 * 2 ^ 400))
def q11EdgeS003G037082F02AtanP6 : Rat := ((6670279591245486492356529117051447976116160954324521688601937553110327901413104051057967433527598576813239366808372200448285234788561 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS003G037082F02AtanH6_exact : hsum (-q11EdgeS003G037082F02AtanDown ^ 2) 6 0 = q11EdgeS003G037082F02AtanH6 := by
  have hBridge1 : q11EdgeS003G037082F02AtanDown = N3.frac (117132839067) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (117132839067 : Int) * (117132839067 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13720101987895721430489 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G037082F02AtanDown * q11EdgeS003G037082F02AtanDown) = N3.frac (13720101987895721430489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G037082F02AtanDown ^ 2) = (q11EdgeS003G037082F02AtanDown * q11EdgeS003G037082F02AtanDown) := pow_two q11EdgeS003G037082F02AtanDown
  have hBridge8 : (q11EdgeS003G037082F02AtanDown ^ 2) = N3.frac (13720101987895721430489) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G037082F02AtanDown ^ 2)) = N3.frac (-13720101987895721430489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13720101987895721430489) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G037082F02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G037082F02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G037082F02AtanH5_exact : hsum (-q11EdgeS003G037082F02AtanDown ^ 2) 5 1 = q11EdgeS003G037082F02AtanH5 := by
  have hBridge1 : q11EdgeS003G037082F02AtanDown = N3.frac (117132839067) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (117132839067 : Int) * (117132839067 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13720101987895721430489 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G037082F02AtanDown * q11EdgeS003G037082F02AtanDown) = N3.frac (13720101987895721430489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G037082F02AtanDown ^ 2) = (q11EdgeS003G037082F02AtanDown * q11EdgeS003G037082F02AtanDown) := pow_two q11EdgeS003G037082F02AtanDown
  have hBridge8 : (q11EdgeS003G037082F02AtanDown ^ 2) = N3.frac (13720101987895721430489) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G037082F02AtanDown ^ 2)) = N3.frac (-13720101987895721430489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13720101987895721430489) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G037082F02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G037082F02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-13720101987895721430489 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G037082F02AtanDown ^ 2)) * q11EdgeS003G037082F02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G037082F02AtanDown ^ 2)) * q11EdgeS003G037082F02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G037082F02AtanDown ^ 2)) * q11EdgeS003G037082F02AtanH6)) = q11EdgeS003G037082F02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G037082F02AtanDown ^ 2) 5 0 q11EdgeS003G037082F02AtanH6 q11EdgeS003G037082F02AtanH5 q11EdgeS003G037082F02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_6b2a5469e0c12d07 : q11EdgeS003G037082F02AtanH4 = N3.frac (13174703097869859428893535) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G037082F02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G037082F02AtanH4_exact : hsum (-q11EdgeS003G037082F02AtanDown ^ 2) 4 2 = q11EdgeS003G037082F02AtanH4 := by
  have hBridge1 : q11EdgeS003G037082F02AtanDown = N3.frac (117132839067) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (117132839067 : Int) * (117132839067 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13720101987895721430489 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G037082F02AtanDown * q11EdgeS003G037082F02AtanDown) = N3.frac (13720101987895721430489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G037082F02AtanDown ^ 2) = (q11EdgeS003G037082F02AtanDown * q11EdgeS003G037082F02AtanDown) := pow_two q11EdgeS003G037082F02AtanDown
  have hBridge8 : (q11EdgeS003G037082F02AtanDown ^ 2) = N3.frac (13720101987895721430489) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G037082F02AtanDown ^ 2)) = N3.frac (-13720101987895721430489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13720101987895721430489) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G037082F02AtanH4 = N3.frac (13174703097869859428893535) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_6b2a5469e0c12d07
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G037082F02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-13720101987895721430489 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-13720101987895721430489 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G037082F02AtanDown ^ 2)) * q11EdgeS003G037082F02AtanH5) = N3.frac (-13720101987895721430489) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-13720101987895721430489 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13174703097869859428893535 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G037082F02AtanDown ^ 2)) * q11EdgeS003G037082F02AtanH5)) = N3.frac (13174703097869859428893535) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13174703097869859428893535 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13174703097869859428893535 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G037082F02AtanDown ^ 2)) * q11EdgeS003G037082F02AtanH5)) = q11EdgeS003G037082F02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G037082F02AtanDown ^ 2) 4 1 q11EdgeS003G037082F02AtanH5 q11EdgeS003G037082F02AtanH4 q11EdgeS003G037082F02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_b68e49aa2ca087ec : q11EdgeS003G037082F02AtanH3 = N3.frac (15935928244957583073122749484862499955410725981591) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G037082F02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G037082F02AtanH3_exact : hsum (-q11EdgeS003G037082F02AtanDown ^ 2) 3 3 = q11EdgeS003G037082F02AtanH3 := by
  have hBridge1 : q11EdgeS003G037082F02AtanDown = N3.frac (117132839067) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (117132839067 : Int) * (117132839067 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13720101987895721430489 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G037082F02AtanDown * q11EdgeS003G037082F02AtanDown) = N3.frac (13720101987895721430489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G037082F02AtanDown ^ 2) = (q11EdgeS003G037082F02AtanDown * q11EdgeS003G037082F02AtanDown) := pow_two q11EdgeS003G037082F02AtanDown
  have hBridge8 : (q11EdgeS003G037082F02AtanDown ^ 2) = N3.frac (13720101987895721430489) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G037082F02AtanDown ^ 2)) = N3.frac (-13720101987895721430489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13720101987895721430489) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G037082F02AtanH3 = N3.frac (15935928244957583073122749484862499955410725981591) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_b68e49aa2ca087ec
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G037082F02AtanH4 = N3.frac (13174703097869859428893535) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_6b2a5469e0c12d07
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-13720101987895721430489 : Int) * (13174703097869859428893535 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-20084252240335575302540525002373322972075998735 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G037082F02AtanDown ^ 2)) * q11EdgeS003G037082F02AtanH4) = N3.frac (-20084252240335575302540525002373322972075998735) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-20084252240335575302540525002373322972075998735 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (15935928244957583073122749484862499955410725981591 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G037082F02AtanDown ^ 2)) * q11EdgeS003G037082F02AtanH4)) = N3.frac (15935928244957583073122749484862499955410725981591) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (15935928244957583073122749484862499955410725981591 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (15935928244957583073122749484862499955410725981591 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G037082F02AtanDown ^ 2)) * q11EdgeS003G037082F02AtanH4)) = q11EdgeS003G037082F02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G037082F02AtanDown ^ 2) 3 2 q11EdgeS003G037082F02AtanH4 q11EdgeS003G037082F02AtanH3 q11EdgeS003G037082F02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_bd0e7f64869c48a2 : q11EdgeS003G037082F02AtanH2 = N3.frac (134954011183972562824433845222136971849131820363159297781798269053531082757) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G037082F02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G037082F02AtanH2_exact : hsum (-q11EdgeS003G037082F02AtanDown ^ 2) 2 4 = q11EdgeS003G037082F02AtanH2 := by
  have hBridge1 : q11EdgeS003G037082F02AtanDown = N3.frac (117132839067) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (117132839067 : Int) * (117132839067 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13720101987895721430489 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G037082F02AtanDown * q11EdgeS003G037082F02AtanDown) = N3.frac (13720101987895721430489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G037082F02AtanDown ^ 2) = (q11EdgeS003G037082F02AtanDown * q11EdgeS003G037082F02AtanDown) := pow_two q11EdgeS003G037082F02AtanDown
  have hBridge8 : (q11EdgeS003G037082F02AtanDown ^ 2) = N3.frac (13720101987895721430489) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G037082F02AtanDown ^ 2)) = N3.frac (-13720101987895721430489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13720101987895721430489) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G037082F02AtanH2 = N3.frac (134954011183972562824433845222136971849131820363159297781798269053531082757) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_bd0e7f64869c48a2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G037082F02AtanH3 = N3.frac (15935928244957583073122749484862499955410725981591) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_b68e49aa2ca087ec
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-13720101987895721430489 : Int) * (15935928244957583073122749484862499955410725981591 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-218642560792606110696012467013550773916887939252672398713081689200127999 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G037082F02AtanDown ^ 2)) * q11EdgeS003G037082F02AtanH3) = N3.frac (-218642560792606110696012467013550773916887939252672398713081689200127999) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-218642560792606110696012467013550773916887939252672398713081689200127999 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (134954011183972562824433845222136971849131820363159297781798269053531082757 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G037082F02AtanDown ^ 2)) * q11EdgeS003G037082F02AtanH3)) = N3.frac (134954011183972562824433845222136971849131820363159297781798269053531082757) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (134954011183972562824433845222136971849131820363159297781798269053531082757 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (134954011183972562824433845222136971849131820363159297781798269053531082757 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G037082F02AtanDown ^ 2)) * q11EdgeS003G037082F02AtanH3)) = q11EdgeS003G037082F02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G037082F02AtanDown ^ 2) 2 3 q11EdgeS003G037082F02AtanH3 q11EdgeS003G037082F02AtanH2 q11EdgeS003G037082F02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_bb7cf7aa360fc5d5 : q11EdgeS003G037082F02AtanH1 = N3.frac (816800260438191211576956556253762200432469173409760192367445040763477577961414521459672228224647241) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G037082F02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G037082F02AtanH1_exact : hsum (-q11EdgeS003G037082F02AtanDown ^ 2) 1 5 = q11EdgeS003G037082F02AtanH1 := by
  have hBridge1 : q11EdgeS003G037082F02AtanDown = N3.frac (117132839067) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (117132839067 : Int) * (117132839067 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13720101987895721430489 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G037082F02AtanDown * q11EdgeS003G037082F02AtanDown) = N3.frac (13720101987895721430489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G037082F02AtanDown ^ 2) = (q11EdgeS003G037082F02AtanDown * q11EdgeS003G037082F02AtanDown) := pow_two q11EdgeS003G037082F02AtanDown
  have hBridge8 : (q11EdgeS003G037082F02AtanDown ^ 2) = N3.frac (13720101987895721430489) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G037082F02AtanDown ^ 2)) = N3.frac (-13720101987895721430489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13720101987895721430489) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G037082F02AtanH1 = N3.frac (816800260438191211576956556253762200432469173409760192367445040763477577961414521459672228224647241) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_bb7cf7aa360fc5d5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G037082F02AtanH2 = N3.frac (134954011183972562824433845222136971849131820363159297781798269053531082757) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_bd0e7f64869c48a2
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-13720101987895721430489 : Int) * (134954011183972562824433845222136971849131820363159297781798269053531082757 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-1851582797119723381708933540505121229857355899183708020721992749359005488044030099722725081978173 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G037082F02AtanDown ^ 2)) * q11EdgeS003G037082F02AtanH2) = N3.frac (-1851582797119723381708933540505121229857355899183708020721992749359005488044030099722725081978173) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-1851582797119723381708933540505121229857355899183708020721992749359005488044030099722725081978173 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (816800260438191211576956556253762200432469173409760192367445040763477577961414521459672228224647241 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G037082F02AtanDown ^ 2)) * q11EdgeS003G037082F02AtanH2)) = N3.frac (816800260438191211576956556253762200432469173409760192367445040763477577961414521459672228224647241) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (816800260438191211576956556253762200432469173409760192367445040763477577961414521459672228224647241 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (816800260438191211576956556253762200432469173409760192367445040763477577961414521459672228224647241 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G037082F02AtanDown ^ 2)) * q11EdgeS003G037082F02AtanH2)) = q11EdgeS003G037082F02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G037082F02AtanDown ^ 2) 1 4 q11EdgeS003G037082F02AtanH2 q11EdgeS003G037082F02AtanH1 q11EdgeS003G037082F02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_cc1efcf5d5bf9aeb : q11EdgeS003G037082F02AtanH0 = N3.frac (990430675437809216940746740075535791741451517025092750438822828688431301007868825986397668241372580072753182884655809239477) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G037082F02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G037082F02AtanH0_exact : hsum (-q11EdgeS003G037082F02AtanDown ^ 2) 0 6 = q11EdgeS003G037082F02AtanH0 := by
  have hBridge1 : q11EdgeS003G037082F02AtanDown = N3.frac (117132839067) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (117132839067 : Int) * (117132839067 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13720101987895721430489 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G037082F02AtanDown * q11EdgeS003G037082F02AtanDown) = N3.frac (13720101987895721430489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G037082F02AtanDown ^ 2) = (q11EdgeS003G037082F02AtanDown * q11EdgeS003G037082F02AtanDown) := pow_two q11EdgeS003G037082F02AtanDown
  have hBridge8 : (q11EdgeS003G037082F02AtanDown ^ 2) = N3.frac (13720101987895721430489) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G037082F02AtanDown ^ 2)) = N3.frac (-13720101987895721430489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13720101987895721430489) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G037082F02AtanH0 = N3.frac (990430675437809216940746740075535791741451517025092750438822828688431301007868825986397668241372580072753182884655809239477) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_cc1efcf5d5bf9aeb
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G037082F02AtanH1 = N3.frac (816800260438191211576956556253762200432469173409760192367445040763477577961414521459672228224647241) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_bb7cf7aa360fc5d5
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-13720101987895721430489 : Int) * (816800260438191211576956556253762200432469173409760192367445040763477577961414521459672228224647241 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-3735527625650590076782141145623779875485213214158302000981023579718033468615033946015792771480485030069538324851975710283 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G037082F02AtanDown ^ 2)) * q11EdgeS003G037082F02AtanH1) = N3.frac (-3735527625650590076782141145623779875485213214158302000981023579718033468615033946015792771480485030069538324851975710283) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-3735527625650590076782141145623779875485213214158302000981023579718033468615033946015792771480485030069538324851975710283 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (990430675437809216940746740075535791741451517025092750438822828688431301007868825986397668241372580072753182884655809239477 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G037082F02AtanDown ^ 2)) * q11EdgeS003G037082F02AtanH1)) = N3.frac (990430675437809216940746740075535791741451517025092750438822828688431301007868825986397668241372580072753182884655809239477) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (990430675437809216940746740075535791741451517025092750438822828688431301007868825986397668241372580072753182884655809239477 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (990430675437809216940746740075535791741451517025092750438822828688431301007868825986397668241372580072753182884655809239477 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G037082F02AtanDown ^ 2)) * q11EdgeS003G037082F02AtanH1)) = q11EdgeS003G037082F02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G037082F02AtanDown ^ 2) 0 5 q11EdgeS003G037082F02AtanH1 q11EdgeS003G037082F02AtanH0 q11EdgeS003G037082F02AtanH1_exact hBridge33
theorem q11EdgeS003G037082F02AtanP0_exact : (q11EdgeS003G037082F02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G037082F02AtanP0 := by
  have hBridge1 : q11EdgeS003G037082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G037082F02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_3a2d15f6c3e5cbac : q11EdgeS003G037082F02AtanP1 = N3.frac (13720101987895721430489) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G037082F02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G037082F02AtanP1_exact : (q11EdgeS003G037082F02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G037082F02AtanP1 := by
  have hBridge1 : q11EdgeS003G037082F02AtanP1 = N3.frac (13720101987895721430489) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_3a2d15f6c3e5cbac
  have hBridge2 : q11EdgeS003G037082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G037082F02AtanDown = N3.frac (117132839067) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (117132839067 : Int) * (117132839067 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13720101987895721430489 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G037082F02AtanDown * q11EdgeS003G037082F02AtanDown) = N3.frac (13720101987895721430489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G037082F02AtanDown ^ 2) = (q11EdgeS003G037082F02AtanDown * q11EdgeS003G037082F02AtanDown) := pow_two q11EdgeS003G037082F02AtanDown
  have hBridge10 : (q11EdgeS003G037082F02AtanDown ^ 2) = N3.frac (13720101987895721430489) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (13720101987895721430489 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13720101987895721430489 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G037082F02AtanP0 * (q11EdgeS003G037082F02AtanDown ^ 2)) = N3.frac (13720101987895721430489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (13720101987895721430489 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (13720101987895721430489 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G037082F02AtanP0 * (q11EdgeS003G037082F02AtanDown ^ 2)) = q11EdgeS003G037082F02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G037082F02AtanDown ^ 2) 0 q11EdgeS003G037082F02AtanP0 q11EdgeS003G037082F02AtanP1 q11EdgeS003G037082F02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_27f116e5b1bd7463 : q11EdgeS003G037082F02AtanP2 = N3.frac (188241198558260126926303539444323260458779121) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G037082F02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G037082F02AtanP2_exact : (q11EdgeS003G037082F02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G037082F02AtanP2 := by
  have hBridge1 : q11EdgeS003G037082F02AtanP2 = N3.frac (188241198558260126926303539444323260458779121) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_27f116e5b1bd7463
  have hBridge2 : q11EdgeS003G037082F02AtanP1 = N3.frac (13720101987895721430489) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_3a2d15f6c3e5cbac
  have hBridge3 : q11EdgeS003G037082F02AtanDown = N3.frac (117132839067) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (117132839067 : Int) * (117132839067 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13720101987895721430489 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G037082F02AtanDown * q11EdgeS003G037082F02AtanDown) = N3.frac (13720101987895721430489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G037082F02AtanDown ^ 2) = (q11EdgeS003G037082F02AtanDown * q11EdgeS003G037082F02AtanDown) := pow_two q11EdgeS003G037082F02AtanDown
  have hBridge10 : (q11EdgeS003G037082F02AtanDown ^ 2) = N3.frac (13720101987895721430489) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (13720101987895721430489 : Int) * (13720101987895721430489 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (188241198558260126926303539444323260458779121 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G037082F02AtanP1 * (q11EdgeS003G037082F02AtanDown ^ 2)) = N3.frac (188241198558260126926303539444323260458779121) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (188241198558260126926303539444323260458779121 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (188241198558260126926303539444323260458779121 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G037082F02AtanP1 * (q11EdgeS003G037082F02AtanDown ^ 2)) = q11EdgeS003G037082F02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G037082F02AtanDown ^ 2) 1 q11EdgeS003G037082F02AtanP1 q11EdgeS003G037082F02AtanP2 q11EdgeS003G037082F02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_2847e2a5a079ca2c : q11EdgeS003G037082F02AtanP3 = N3.frac (2582688442543057978354018039392591754722907016654887591680606020169) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G037082F02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G037082F02AtanP3_exact : (q11EdgeS003G037082F02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G037082F02AtanP3 := by
  have hBridge1 : q11EdgeS003G037082F02AtanP3 = N3.frac (2582688442543057978354018039392591754722907016654887591680606020169) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_2847e2a5a079ca2c
  have hBridge2 : q11EdgeS003G037082F02AtanP2 = N3.frac (188241198558260126926303539444323260458779121) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_27f116e5b1bd7463
  have hBridge3 : q11EdgeS003G037082F02AtanDown = N3.frac (117132839067) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (117132839067 : Int) * (117132839067 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13720101987895721430489 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G037082F02AtanDown * q11EdgeS003G037082F02AtanDown) = N3.frac (13720101987895721430489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G037082F02AtanDown ^ 2) = (q11EdgeS003G037082F02AtanDown * q11EdgeS003G037082F02AtanDown) := pow_two q11EdgeS003G037082F02AtanDown
  have hBridge10 : (q11EdgeS003G037082F02AtanDown ^ 2) = N3.frac (13720101987895721430489) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (188241198558260126926303539444323260458779121 : Int) * (13720101987895721430489 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (2582688442543057978354018039392591754722907016654887591680606020169 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G037082F02AtanP2 * (q11EdgeS003G037082F02AtanDown ^ 2)) = N3.frac (2582688442543057978354018039392591754722907016654887591680606020169) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2582688442543057978354018039392591754722907016654887591680606020169 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (2582688442543057978354018039392591754722907016654887591680606020169 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G037082F02AtanP2 * (q11EdgeS003G037082F02AtanDown ^ 2)) = q11EdgeS003G037082F02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G037082F02AtanDown ^ 2) 2 q11EdgeS003G037082F02AtanP2 q11EdgeS003G037082F02AtanP3 q11EdgeS003G037082F02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_cb527c738bf94ad8 : q11EdgeS003G037082F02AtanP4 = N3.frac (35434748834650314488133241269051867842959216632832554234653378587938507535787201865532641) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G037082F02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G037082F02AtanP4_exact : (q11EdgeS003G037082F02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G037082F02AtanP4 := by
  have hBridge1 : q11EdgeS003G037082F02AtanP4 = N3.frac (35434748834650314488133241269051867842959216632832554234653378587938507535787201865532641) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_cb527c738bf94ad8
  have hBridge2 : q11EdgeS003G037082F02AtanP3 = N3.frac (2582688442543057978354018039392591754722907016654887591680606020169) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_2847e2a5a079ca2c
  have hBridge3 : q11EdgeS003G037082F02AtanDown = N3.frac (117132839067) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (117132839067 : Int) * (117132839067 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13720101987895721430489 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G037082F02AtanDown * q11EdgeS003G037082F02AtanDown) = N3.frac (13720101987895721430489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G037082F02AtanDown ^ 2) = (q11EdgeS003G037082F02AtanDown * q11EdgeS003G037082F02AtanDown) := pow_two q11EdgeS003G037082F02AtanDown
  have hBridge10 : (q11EdgeS003G037082F02AtanDown ^ 2) = N3.frac (13720101987895721430489) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2582688442543057978354018039392591754722907016654887591680606020169 : Int) * (13720101987895721430489 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (35434748834650314488133241269051867842959216632832554234653378587938507535787201865532641 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G037082F02AtanP3 * (q11EdgeS003G037082F02AtanDown ^ 2)) = N3.frac (35434748834650314488133241269051867842959216632832554234653378587938507535787201865532641) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (35434748834650314488133241269051867842959216632832554234653378587938507535787201865532641 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (35434748834650314488133241269051867842959216632832554234653378587938507535787201865532641 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G037082F02AtanP3 * (q11EdgeS003G037082F02AtanDown ^ 2)) = q11EdgeS003G037082F02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G037082F02AtanDown ^ 2) 3 q11EdgeS003G037082F02AtanP3 q11EdgeS003G037082F02AtanP4 q11EdgeS003G037082F02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_415684e7d909090d : q11EdgeS003G037082F02AtanP5 = N3.frac (486168367926871378174003176879673362282993460873122185122400701183709770319433624775987513413151173620442091449) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G037082F02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G037082F02AtanP5_exact : (q11EdgeS003G037082F02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G037082F02AtanP5 := by
  have hBridge1 : q11EdgeS003G037082F02AtanP5 = N3.frac (486168367926871378174003176879673362282993460873122185122400701183709770319433624775987513413151173620442091449) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_415684e7d909090d
  have hBridge2 : q11EdgeS003G037082F02AtanP4 = N3.frac (35434748834650314488133241269051867842959216632832554234653378587938507535787201865532641) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_cb527c738bf94ad8
  have hBridge3 : q11EdgeS003G037082F02AtanDown = N3.frac (117132839067) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (117132839067 : Int) * (117132839067 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13720101987895721430489 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G037082F02AtanDown * q11EdgeS003G037082F02AtanDown) = N3.frac (13720101987895721430489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G037082F02AtanDown ^ 2) = (q11EdgeS003G037082F02AtanDown * q11EdgeS003G037082F02AtanDown) := pow_two q11EdgeS003G037082F02AtanDown
  have hBridge10 : (q11EdgeS003G037082F02AtanDown ^ 2) = N3.frac (13720101987895721430489) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (35434748834650314488133241269051867842959216632832554234653378587938507535787201865532641 : Int) * (13720101987895721430489 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (486168367926871378174003176879673362282993460873122185122400701183709770319433624775987513413151173620442091449 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G037082F02AtanP4 * (q11EdgeS003G037082F02AtanDown ^ 2)) = N3.frac (486168367926871378174003176879673362282993460873122185122400701183709770319433624775987513413151173620442091449) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (486168367926871378174003176879673362282993460873122185122400701183709770319433624775987513413151173620442091449 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (486168367926871378174003176879673362282993460873122185122400701183709770319433624775987513413151173620442091449 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G037082F02AtanP4 * (q11EdgeS003G037082F02AtanDown ^ 2)) = q11EdgeS003G037082F02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G037082F02AtanDown ^ 2) 4 q11EdgeS003G037082F02AtanP4 q11EdgeS003G037082F02AtanP5 q11EdgeS003G037082F02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_a24dacbbe2af4890 : q11EdgeS003G037082F02AtanP6 = N3.frac (6670279591245486492356529117051447976116160954324521688601937553110327901413104051057967433527598576813239366808372200448285234788561) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS003G037082F02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G037082F02AtanP6_exact : (q11EdgeS003G037082F02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G037082F02AtanP6 := by
  have hBridge1 : q11EdgeS003G037082F02AtanP6 = N3.frac (6670279591245486492356529117051447976116160954324521688601937553110327901413104051057967433527598576813239366808372200448285234788561) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_a24dacbbe2af4890
  have hBridge2 : q11EdgeS003G037082F02AtanP5 = N3.frac (486168367926871378174003176879673362282993460873122185122400701183709770319433624775987513413151173620442091449) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_415684e7d909090d
  have hBridge3 : q11EdgeS003G037082F02AtanDown = N3.frac (117132839067) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (117132839067 : Int) * (117132839067 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13720101987895721430489 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G037082F02AtanDown * q11EdgeS003G037082F02AtanDown) = N3.frac (13720101987895721430489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G037082F02AtanDown ^ 2) = (q11EdgeS003G037082F02AtanDown * q11EdgeS003G037082F02AtanDown) := pow_two q11EdgeS003G037082F02AtanDown
  have hBridge10 : (q11EdgeS003G037082F02AtanDown ^ 2) = N3.frac (13720101987895721430489) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (486168367926871378174003176879673362282993460873122185122400701183709770319433624775987513413151173620442091449 : Int) * (13720101987895721430489 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (6670279591245486492356529117051447976116160954324521688601937553110327901413104051057967433527598576813239366808372200448285234788561 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G037082F02AtanP5 * (q11EdgeS003G037082F02AtanDown ^ 2)) = N3.frac (6670279591245486492356529117051447976116160954324521688601937553110327901413104051057967433527598576813239366808372200448285234788561) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6670279591245486492356529117051447976116160954324521688601937553110327901413104051057967433527598576813239366808372200448285234788561 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (6670279591245486492356529117051447976116160954324521688601937553110327901413104051057967433527598576813239366808372200448285234788561 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G037082F02AtanP5 * (q11EdgeS003G037082F02AtanDown ^ 2)) = q11EdgeS003G037082F02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G037082F02AtanDown ^ 2) 5 q11EdgeS003G037082F02AtanP5 q11EdgeS003G037082F02AtanP6 q11EdgeS003G037082F02AtanP5_exact hBridge19
def q11EdgeS003G037082F02AtanSeries : QI := ⟨((1823248051250802005545201797969435729354447767185581261012521643351651685017488877953430596578501651506080221311589111403964309930485437592597182008447122686197 : Rat) / (5005 * 2 ^ 520)), ((1823248051267027964804671143213278099620566365429089212314945611730916692216931162474819825645400857512782225349878694615666781890712330868812222511951949709067 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS003G037082F02AtanShifted : QI := ⟨((1823248051250802005545201797969435729354447767185581261012521643351651685017488877953430596578501651506080221311589111403964309930485437592597182008447122686197 : Rat) / (5005 * 2 ^ 520)), ((1823248051267027964804671143213278099620566365429089212314945611730916692216931162474819825645400857512782225349878694615666781890712330868812222511951949709067 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS003G037082F02AtanPositive : QI := ⟨((479921480520499947029095364105238125328799930432961856657246233419105554836509273822750170964866136078537615387866422466070395705504161917191998048262943457116837887086968673 : Rat) / (95462799072265625 * 2 ^ 520)), ((479921480520809432642829897910441117278354938977731408581637174611204327193200453261426019699705811550012940620220892401122426117348659550408942349455251530705682806844670111 : Rat) / (95462799072265625 * 2 ^ 520))⟩
def q11EdgeS003G037082F02AtanValue : QI := ⟨((201302013455 : Rat) / 137438953472), ((805208053821 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_5d6b704562d5b974 : q11EdgeS003G037082F02AtanSeries.lo = N3.frac (1823248051250802005545201797969435729354447767185581261012521643351651685017488877953430596578501651506080221311589111403964309930485437592597182008447122686197) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G037082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8bb3ec407eed0d44 : q11EdgeS003G037082F02AtanSeries.hi = N3.frac (1823248051267027964804671143213278099620566365429089212314945611730916692216931162474819825645400857512782225349878694615666781890712330868812222511951949709067) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G037082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G037082F02AtanSeries_exact : atser q11EdgeS003G037082F02AtanRatio = q11EdgeS003G037082F02AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G037082F02AtanRatio q11EdgeS003G037082F02AtanDown q11EdgeS003G037082F02AtanUp q11EdgeS003G037082F02AtanH0 q11EdgeS003G037082F02AtanP6 q11EdgeS003G037082F02AtanSeries
    q11EdgeS003G037082F02AtanDown_exact q11EdgeS003G037082F02AtanUp_exact q11EdgeS003G037082F02AtanH0_exact q11EdgeS003G037082F02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G037082F02AtanDown = N3.frac (117132839067) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G037082F02AtanUp = N3.frac (29283209767) (274877906944) := rfl
  have hBridge6 : q11EdgeS003G037082F02AtanH0 = N3.frac (990430675437809216940746740075535791741451517025092750438822828688431301007868825986397668241372580072753182884655809239477) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_cc1efcf5d5bf9aeb
  have hBridge7 : q11EdgeS003G037082F02AtanP6 = N3.frac (6670279591245486492356529117051447976116160954324521688601937553110327901413104051057967433527598576813239366808372200448285234788561) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_a24dacbbe2af4890
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (117132839067 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 117132839067 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS003G037082F02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (117132839067 : Int) * (990430675437809216940746740075535791741451517025092750438822828688431301007868825986397668241372580072753182884655809239477 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (116011956913077016774969777980072613317849868216683199737899028021687734265640134094910945605180751332848369722440407727334311104247959 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G037082F02AtanDown * q11EdgeS003G037082F02AtanH0) = N3.frac (116011956913077016774969777980072613317849868216683199737899028021687734265640134094910945605180751332848369722440407727334311104247959) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (117132839067 : Int) * (6670279591245486492356529117051447976116160954324521688601937553110327901413104051057967433527598576813239366808372200448285234788561 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (781308785893252111399319650654286861345737140760763336642761839632855803371820958697498650479515224200843404467314042383345659662600825385512587 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS003G037082F02AtanDown * q11EdgeS003G037082F02AtanP6) = N3.frac (781308785893252111399319650654286861345737140760763336642761839632855803371820958697498650479515224200843404467314042383345659662600825385512587) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (781308785893252111399319650654286861345737140760763336642761839632855803371820958697498650479515224200843404467314042383345659662600825385512587 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (781308785893252111399319650654286861345737140760763336642761839632855803371820958697498650479515224200843404467314042383345659662600825385512587 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS003G037082F02AtanDown * q11EdgeS003G037082F02AtanP6) / (13 : Rat)) = N3.frac (781308785893252111399319650654286861345737140760763336642761839632855803371820958697498650479515224200843404467314042383345659662600825385512587) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((116011956913077016774969777980072613317849868216683199737899028021687734265640134094910945605180751332848369722440407727334311104247959 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (781308785893252111399319650654286861345737140760763336642761839632855803371820958697498650479515224200843404467314042383345659662600825385512587 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1823248051250802005545201797969435729354447767185581261012521643351651685017488877953430596578501651506080221311589111403964309930485437592597182008447122686197 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS003G037082F02AtanDown * q11EdgeS003G037082F02AtanH0) - ((q11EdgeS003G037082F02AtanDown * q11EdgeS003G037082F02AtanP6) / (13 : Rat))) = N3.frac (1823248051250802005545201797969435729354447767185581261012521643351651685017488877953430596578501651506080221311589111403964309930485437592597182008447122686197) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((116011956913077016774969777980072613317849868216683199737899028021687734265640134094910945605180751332848369722440407727334311104247959 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (781308785893252111399319650654286861345737140760763336642761839632855803371820958697498650479515224200843404467314042383345659662600825385512587 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1823248051251403613310339602095213205485451568068817478610907431120866611634006176922026898716698725466949448034223760825404141743120613750537384643993967378187 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS003G037082F02AtanDown * q11EdgeS003G037082F02AtanH0) + ((q11EdgeS003G037082F02AtanDown * q11EdgeS003G037082F02AtanP6) / (13 : Rat))) = N3.frac (1823248051251403613310339602095213205485451568068817478610907431120866611634006176922026898716698725466949448034223760825404141743120613750537384643993967378187) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((29283209767 : Int) * 1099511627776 - (117132839067 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS003G037082F02AtanUp - q11EdgeS003G037082F02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((1823248051251403613310339602095213205485451568068817478610907431120866611634006176922026898716698725466949448034223760825404141743120613750537384643993967378187 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1823248051267027964804671143213278099620566365429089212314945611730916692216931162474819825645400857512782225349878694615666781890712330868812222511951949709067 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS003G037082F02AtanDown * q11EdgeS003G037082F02AtanH0) + ((q11EdgeS003G037082F02AtanDown * q11EdgeS003G037082F02AtanP6) / (13 : Rat))) + (q11EdgeS003G037082F02AtanUp - q11EdgeS003G037082F02AtanDown)) = N3.frac (1823248051267027964804671143213278099620566365429089212314945611730916692216931162474819825645400857512782225349878694615666781890712330868812222511951949709067) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS003G037082F02AtanSeries.lo = N3.frac (1823248051250802005545201797969435729354447767185581261012521643351651685017488877953430596578501651506080221311589111403964309930485437592597182008447122686197) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5d6b704562d5b974
  have hBridge52 : q11EdgeS003G037082F02AtanSeries.hi = N3.frac (1823248051267027964804671143213278099620566365429089212314945611730916692216931162474819825645400857512782225349878694615666781890712330868812222511951949709067) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8bb3ec407eed0d44
  have hInt53 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (1823248051250802005545201797969435729354447767185581261012521643351651685017488877953430596578501651506080221311589111403964309930485437592597182008447122686197 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1823248051250802005545201797969435729354447767185581261012521643351651685017488877953430596578501651506080221311589111403964309930485437592597182008447122686197 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS003G037082F02AtanDown * q11EdgeS003G037082F02AtanH0) - ((q11EdgeS003G037082F02AtanDown * q11EdgeS003G037082F02AtanP6) / (13 : Rat))) = q11EdgeS003G037082F02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (1823248051267027964804671143213278099620566365429089212314945611730916692216931162474819825645400857512782225349878694615666781890712330868812222511951949709067 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1823248051267027964804671143213278099620566365429089212314945611730916692216931162474819825645400857512782225349878694615666781890712330868812222511951949709067 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS003G037082F02AtanDown * q11EdgeS003G037082F02AtanH0) + ((q11EdgeS003G037082F02AtanDown * q11EdgeS003G037082F02AtanP6) / (13 : Rat))) + (q11EdgeS003G037082F02AtanUp - q11EdgeS003G037082F02AtanDown)) = q11EdgeS003G037082F02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_4a765ede99523156 : q11EdgeS003G037082F02AtanShifted.lo = N3.frac (1823248051250802005545201797969435729354447767185581261012521643351651685017488877953430596578501651506080221311589111403964309930485437592597182008447122686197) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G037082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_57ed78f89fbdc547 : q11EdgeS003G037082F02AtanShifted.hi = N3.frac (1823248051267027964804671143213278099620566365429089212314945611730916692216931162474819825645400857512782225349878694615666781890712330868812222511951949709067) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G037082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G037082F02AtanShifted_exact : atanS q11EdgeS003G037082F02AtanReduced = q11EdgeS003G037082F02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G037082F02AtanReduced q11EdgeS003G037082F02AtanRatio q11EdgeS003G037082F02AtanIndex q11EdgeS003G037082F02AtanSeries q11EdgeS003G037082F02AtanShifted
    q11EdgeS003G037082F02AtanIndex_exact q11EdgeS003G037082F02AtanRatio_exact q11EdgeS003G037082F02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G037082F02AtanSeries.lo = N3.frac (1823248051250802005545201797969435729354447767185581261012521643351651685017488877953430596578501651506080221311589111403964309930485437592597182008447122686197) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5d6b704562d5b974
  have hBridge5 : q11EdgeS003G037082F02AtanSeries.hi = N3.frac (1823248051267027964804671143213278099620566365429089212314945611730916692216931162474819825645400857512782225349878694615666781890712330868812222511951949709067) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8bb3ec407eed0d44
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (1823248051250802005545201797969435729354447767185581261012521643351651685017488877953430596578501651506080221311589111403964309930485437592597182008447122686197 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1823248051250802005545201797969435729354447767185581261012521643351651685017488877953430596578501651506080221311589111403964309930485437592597182008447122686197 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS003G037082F02AtanSeries.lo) = N3.frac (1823248051250802005545201797969435729354447767185581261012521643351651685017488877953430596578501651506080221311589111403964309930485437592597182008447122686197) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (1823248051267027964804671143213278099620566365429089212314945611730916692216931162474819825645400857512782225349878694615666781890712330868812222511951949709067 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1823248051267027964804671143213278099620566365429089212314945611730916692216931162474819825645400857512782225349878694615666781890712330868812222511951949709067 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS003G037082F02AtanSeries.hi) = N3.frac (1823248051267027964804671143213278099620566365429089212314945611730916692216931162474819825645400857512782225349878694615666781890712330868812222511951949709067) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS003G037082F02AtanShifted.lo = N3.frac (1823248051250802005545201797969435729354447767185581261012521643351651685017488877953430596578501651506080221311589111403964309930485437592597182008447122686197) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4a765ede99523156
  have hBridge17 : q11EdgeS003G037082F02AtanShifted.hi = N3.frac (1823248051267027964804671143213278099620566365429089212314945611730916692216931162474819825645400857512782225349878694615666781890712330868812222511951949709067) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_57ed78f89fbdc547
  have hInt18 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (1823248051250802005545201797969435729354447767185581261012521643351651685017488877953430596578501651506080221311589111403964309930485437592597182008447122686197 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1823248051250802005545201797969435729354447767185581261012521643351651685017488877953430596578501651506080221311589111403964309930485437592597182008447122686197 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS003G037082F02AtanSeries.lo) = q11EdgeS003G037082F02AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (1823248051267027964804671143213278099620566365429089212314945611730916692216931162474819825645400857512782225349878694615666781890712330868812222511951949709067 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1823248051267027964804671143213278099620566365429089212314945611730916692216931162474819825645400857512782225349878694615666781890712330868812222511951949709067 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS003G037082F02AtanSeries.hi) = q11EdgeS003G037082F02AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS003G037082F02AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_545d3229e8b51b98 : q11EdgeS003G037082F02AtanPositive.lo = N3.frac (479921480520499947029095364105238125328799930432961856657246233419105554836509273822750170964866136078537615387866422466070395705504161917191998048262943457116837887086968673) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G037082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d9878924c5f00f59 : q11EdgeS003G037082F02AtanPositive.hi = N3.frac (479921480520809432642829897910441117278354938977731408581637174611204327193200453261426019699705811550012940620220892401122426117348659550408942349455251530705682806844670111) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G037082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G037082F02AtanPositive_exact : atanP q11EdgeS003G037082F02AtanMagnitude = q11EdgeS003G037082F02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G037082F02AtanMagnitude q11EdgeS003G037082F02AtanReduced q11EdgeS003G037082F02AtanShifted q11EdgeS003G037082F02AtanPositive
    q11EdgeS003G037082F02AtanReduced_exact q11EdgeS003G037082F02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G037082F02AtanMagnitude = N3.frac (25176680531542607594501) (2682114490150000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (2682114490150000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2682114490149999999999 rfl
  have hInt7 : (1 : Int) * 2682114490150000000000 < (25176680531542607594501 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22494566041392607594500 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G037082F02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G037082F02AtanShifted.lo = N3.frac (1823248051250802005545201797969435729354447767185581261012521643351651685017488877953430596578501651506080221311589111403964309930485437592597182008447122686197) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4a765ede99523156
  have hBridge24 : q11EdgeS003G037082F02AtanShifted.hi = N3.frac (1823248051267027964804671143213278099620566365429089212314945611730916692216931162474819825645400857512782225349878694615666781890712330868812222511951949709067) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_57ed78f89fbdc547
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (1823248051267027964804671143213278099620566365429089212314945611730916692216931162474819825645400857512782225349878694615666781890712330868812222511951949709067 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (479921480520499947029095364105238125328799930432961856657246233419105554836509273822750170964866136078537615387866422466070395705504161917191998048262943457116837887086968673 : Int) * 100000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G037082F02AtanShifted.hi) = N3.frac (479921480520499947029095364105238125328799930432961856657246233419105554836509273822750170964866136078537615387866422466070395705504161917191998048262943457116837887086968673) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (1823248051250802005545201797969435729354447767185581261012521643351651685017488877953430596578501651506080221311589111403964309930485437592597182008447122686197 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (479921480520809432642829897910441117278354938977731408581637174611204327193200453261426019699705811550012940620220892401122426117348659550408942349455251530705682806844670111 : Int) * 200000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G037082F02AtanShifted.lo) = N3.frac (479921480520809432642829897910441117278354938977731408581637174611204327193200453261426019699705811550012940620220892401122426117348659550408942349455251530705682806844670111) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G037082F02AtanPositive.lo = N3.frac (479921480520499947029095364105238125328799930432961856657246233419105554836509273822750170964866136078537615387866422466070395705504161917191998048262943457116837887086968673) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_545d3229e8b51b98
  have hBridge46 : q11EdgeS003G037082F02AtanPositive.hi = N3.frac (479921480520809432642829897910441117278354938977731408581637174611204327193200453261426019699705811550012940620220892401122426117348659550408942349455251530705682806844670111) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d9878924c5f00f59
  have hInt47 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (479921480520499947029095364105238125328799930432961856657246233419105554836509273822750170964866136078537615387866422466070395705504161917191998048262943457116837887086968673 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (479921480520499947029095364105238125328799930432961856657246233419105554836509273822750170964866136078537615387866422466070395705504161917191998048262943457116837887086968673 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G037082F02AtanShifted.hi) = q11EdgeS003G037082F02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (479921480520809432642829897910441117278354938977731408581637174611204327193200453261426019699705811550012940620220892401122426117348659550408942349455251530705682806844670111 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (479921480520809432642829897910441117278354938977731408581637174611204327193200453261426019699705811550012940620220892401122426117348659550408942349455251530705682806844670111 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G037082F02AtanShifted.lo) = q11EdgeS003G037082F02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G037082F02AtanValue_exact : atanI q11EdgeS003G037082F02AtanArgument = q11EdgeS003G037082F02AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G037082F02AtanArgument q11EdgeS003G037082F02AtanMagnitude q11EdgeS003G037082F02AtanPositive q11EdgeS003G037082F02AtanValue
    q11EdgeS003G037082F02AtanMagnitude_exact q11EdgeS003G037082F02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G037082F02AtanArgument = N3.frac (25176680531542607594501) (2682114490150000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (2682114490150000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2682114490149999999999 rfl
  have hInt7 : (0 : Int) * 2682114490150000000000 ≤ (25176680531542607594501 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 25176680531542607594501 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G037082F02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G037082F02AtanPositive.lo = N3.frac (479921480520499947029095364105238125328799930432961856657246233419105554836509273822750170964866136078537615387866422466070395705504161917191998048262943457116837887086968673) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_545d3229e8b51b98
  have hBridge10 : q11EdgeS003G037082F02AtanPositive.hi = N3.frac (479921480520809432642829897910441117278354938977731408581637174611204327193200453261426019699705811550012940620220892401122426117348659550408942349455251530705682806844670111) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d9878924c5f00f59
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1610416107640 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) ≤ (479921480520499947029095364105238125328799930432961856657246233419105554836509273822750170964866136078537615387866422466070395705504161917191998048262943457116837887086968673 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 263604703327253138777779276190761684815661442316577220564433415812851694667602377067826474679571689414548738947696261303940011893313176267213431138676013048901416527748661248 rfl
  have hInt13 : (479921480520499947029095364105238125328799930432961856657246233419105554836509273822750170964866136078537615387866422466070395705504161917191998048262943457116837887086968673 : Int) * 1099511627776 < ((1610416107640 : Int)+1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 64061696523150662410541012461680990321224426492333564862844050133571298352505545875988861562251316716255018133472501804082635486929951577424754473020524551098583472251338751 rfl
  have hBridge14 : (rdn q11EdgeS003G037082F02AtanPositive.lo) = N3.frac (1610416107640) 1099511627776 := root129_rdn_cert (1610416107640 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1610416107642 : Int)-1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) < (479921480520809432642829897910441117278354938977731408581637174611204327193200453261426019699705811550012940620220892401122426117348659550408942349455251530705682806844670111 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 276221334407360984092699964098970133591934580696903462650367053543219091607278866585932918467163785728813641185238455576916627800411884371256713129117147327319828135344603135 rfl
  have hInt17 : (479921480520809432642829897910441117278354938977731408581637174611204327193200453261426019699705811550012940620220892401122426117348659550408942349455251530705682806844670111 : Int) * 1099511627776 ≤ (1610416107642 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 51445065443042817095620324553472541544951288112007322776910412403203901412829056357882417774659220401990115895930307531106019579831243473381472482579390272680171864655396864 rfl
  have hBridge18 : (rup q11EdgeS003G037082F02AtanPositive.hi) = N3.frac (1610416107642) 1099511627776 := root129_rup_cert (1610416107642 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G037082F02AtanValue.lo = N3.frac (201302013455) (137438953472) := rfl
  have hBridge20 : q11EdgeS003G037082F02AtanValue.hi = N3.frac (805208053821) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1610416107640 : Int) * 137438953472 = (201302013455 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G037082F02AtanPositive.lo) = q11EdgeS003G037082F02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1610416107642 : Int) * 549755813888 = (805208053821 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G037082F02AtanPositive.hi) = q11EdgeS003G037082F02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G037082F02 : EV := ⟨⟨((1901864731015 : Rat) / 549755813888), ((3803729462643 : Rat) / 1099511627776)⟩, ⟨((3449617111655 : Rat) / 2199023255552), ((3449617111911 : Rat) / 2199023255552)⟩, ⟨((201302013455 : Rat) / 137438953472), ((805208053821 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS003G037082F02AtU_exact : edge q11EdgeS003G037082F02U q11EdgeS003G037082Y = q11EdgeS003G037082F02 := by
  refine q11Edge082_exact q11EdgeS003G037082F02U q11EdgeS003G037082Y q11EdgeS003G037082F02LogArgument q11EdgeS003G037082F02AtanArgument q11EdgeS003G037082F02LogValue q11EdgeS003G037082F02AtanValue q11EdgeS003G037082F02
    q11EdgeS003G037082F02LogArgument_exact q11EdgeS003G037082F02AtanArgument_exact q11EdgeS003G037082F02LogValue_exact q11EdgeS003G037082F02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G037082F02U = N3.frac (25176680531542607594501) (5274355490485406245000) := rfl
  have hBridge5 : q11EdgeS003G037082Y = N3.frac (536422898030000000) (1054871098097081249) := rfl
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
  have hInt17 : 0 < (5274355490485406245000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5274355490485406244999 rfl
  have hInt18 : (0 : Int) * 5274355490485406245000 ≤ (25176680531542607594501 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 25176680531542607594501 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G037082F02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1054871098097081249 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1054871098097081248 rfl
  have hInt22 : (0 : Int) * 1054871098097081249 ≤ (536422898030000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 536422898030000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G037082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G037082F02LogValue.lo = N3.frac (3449617111655) (1099511627776) := rfl
  have hBridge25 : q11EdgeS003G037082F02LogValue.hi = N3.frac (3449617111911) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (3449617111655 : Int) * (2199023255552 : Int) = (3449617111655 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G037082F02LogValue.lo) = N3.frac (3449617111655) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (3449617111911 : Int) * (2199023255552 : Int) = (3449617111911 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G037082F02LogValue.hi) = N3.frac (3449617111911) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G037082F02AtanValue.lo = N3.frac (201302013455) (137438953472) := rfl
  have hBridge37 : q11EdgeS003G037082F02AtanValue.hi = N3.frac (805208053821) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((3449617111655 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1250593856103 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G037082F02LogValue.lo) - (1 : Rat)) = N3.frac (1250593856103) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5274355490485406245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (11598430381625783801625171722240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (25176680531542607594501 : Int) * (1250593856103 : Int) * (11598430381625783801625171722240000 : Int) = (31485801989815197354650778568089603 : Int) * 5274355490485406245000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS003G037082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G037082F02LogValue.lo) - (1 : Rat))) = N3.frac (31485801989815197354650778568089603) (11598430381625783801625171722240000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1054871098097081249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1132659216955642949377458176 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (536422898030000000 : Int) * (201302013455 : Int) * (1132659216955642949377458176 : Int) = (843617261225040257762890625 : Int) * 1054871098097081249 * 137438953472 := rfl
  have hBridge52 : (q11EdgeS003G037082Y * q11EdgeS003G037082F02AtanValue.lo) = N3.frac (843617261225040257762890625) (1132659216955642949377458176) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (11598430381625783801625171722240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1132659216955642949377458176 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (11598430381625783801625171722240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((31485801989815197354650778568089603 : Int) * 1132659216955642949377458176 + (843617261225040257762890625 : Int) * 11598430381625783801625171722240000) * (11598430381625783801625171722240000 : Int) = (40124442744759609594142778568089603 : Int) * 11598430381625783801625171722240000 * 1132659216955642949377458176 := rfl
  have hBridge57 : ((q11EdgeS003G037082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G037082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS003G037082Y * q11EdgeS003G037082F02AtanValue.lo)) = N3.frac (40124442744759609594142778568089603) (11598430381625783801625171722240000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((3449617111911 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1250593856359 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G037082F02LogValue.hi) - (1 : Rat)) = N3.frac (1250593856359) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5274355490485406245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (11598430381625783801625171722240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (25176680531542607594501 : Int) * (1250593856359 : Int) * (11598430381625783801625171722240000 : Int) = (31485801996260427570725686112281859 : Int) * 5274355490485406245000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS003G037082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G037082F02LogValue.hi) - (1 : Rat))) = N3.frac (31485801996260427570725686112281859) (11598430381625783801625171722240000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1054871098097081249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4530636867822571797509832704 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (536422898030000000 : Int) * (805208053821 : Int) * (4530636867822571797509832704 : Int) = (3374469044904351834942421875 : Int) * 1054871098097081249 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS003G037082Y * q11EdgeS003G037082F02AtanValue.hi) = N3.frac (3374469044904351834942421875) (4530636867822571797509832704) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (11598430381625783801625171722240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4530636867822571797509832704 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (11598430381625783801625171722240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((31485801996260427570725686112281859 : Int) * 4530636867822571797509832704 + (3374469044904351834942421875 : Int) * 11598430381625783801625171722240000) * (11598430381625783801625171722240000 : Int) = (40124442751215568268178286112281859 : Int) * 11598430381625783801625171722240000 * 4530636867822571797509832704 := rfl
  have hBridge77 : ((q11EdgeS003G037082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G037082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS003G037082Y * q11EdgeS003G037082F02AtanValue.hi)) = N3.frac (40124442751215568268178286112281859) (11598430381625783801625171722240000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (11598430381625783801625171722240000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (3803729462030 : Int) * 11598430381625783801625171722240000 ≤ (40124442744759609594142778568089603 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1701422141390504013402058604412928 rfl
  have hInt80 : (40124442744759609594142778568089603 : Int) * 1099511627776 < ((3803729462030 : Int)+1) * 11598430381625783801625171722240000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9897008240235279788223113117827071 rfl
  have hBridge81 : (rdn ((q11EdgeS003G037082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G037082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS003G037082Y * q11EdgeS003G037082F02AtanValue.lo))) = N3.frac (3803729462030) 1099511627776 := root129_rdn_cert (3803729462030 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (11598430381625783801625171722240000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((3803729462643 : Int)-1) * 11598430381625783801625171722240000 < (40124442751215568268178286112281859 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1863659129778304155952614247235583 rfl
  have hInt84 : (40124442751215568268178286112281859 : Int) * 1099511627776 ≤ (3803729462643 : Int) * 11598430381625783801625171722240000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9734771251847479645672557475004416 rfl
  have hBridge85 : (rup ((q11EdgeS003G037082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G037082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS003G037082Y * q11EdgeS003G037082F02AtanValue.hi))) = N3.frac (3803729462643) 1099511627776 := root129_rup_cert (3803729462643 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G037082F02.g.lo = N3.frac (1901864731015) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (3803729462030 : Int) * 549755813888 = (1901864731015 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G037082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G037082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS003G037082Y * q11EdgeS003G037082F02AtanValue.lo))) = q11EdgeS003G037082F02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G037082F02.g.hi = N3.frac (3803729462643) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3803729462643 : Int) * 1099511627776 = (3803729462643 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G037082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G037082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS003G037082Y * q11EdgeS003G037082F02AtanValue.hi))) = q11EdgeS003G037082F02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G037082F02.l.lo = N3.frac (3449617111655) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (3449617111655 : Int) * 2199023255552 = (3449617111655 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G037082F02LogValue.lo) = q11EdgeS003G037082F02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G037082F02.l.hi = N3.frac (3449617111911) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (3449617111911 : Int) * 2199023255552 = (3449617111911 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G037082F02LogValue.hi) = q11EdgeS003G037082F02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G037082F02.a.lo = N3.frac (201302013455) (137438953472) := rfl
  have hInt107 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (201302013455 : Int) * 137438953472 = (201302013455 : Int) * 137438953472 := rfl
  have hBridge110 : q11EdgeS003G037082F02AtanValue.lo = q11EdgeS003G037082F02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G037082F02.a.hi = N3.frac (805208053821) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (805208053821 : Int) * 549755813888 = (805208053821 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS003G037082F02AtanValue.hi = q11EdgeS003G037082F02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G037082F02_exact : edge (q11EdgeS003G037082X + frequencyEdge 2) q11EdgeS003G037082Y = q11EdgeS003G037082F02 := by
  rw [q11EdgeS003G037082F02U_exact]
  exact q11EdgeS003G037082F02AtU_exact

end Li2Lean.P0.Q11Data
end
