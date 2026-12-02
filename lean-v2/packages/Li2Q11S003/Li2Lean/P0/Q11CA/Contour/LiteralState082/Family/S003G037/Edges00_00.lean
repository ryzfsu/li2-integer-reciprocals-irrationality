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
def q11EdgeS003G037082P00U : Rat := ((10672202932707740420751 : Rat) / 5274355490485406245000)
def q11EdgeS003G037082P00LogArgument : Rat := ((121089653575168289858390868187028802511404001 : Rat) / 27818825840013550286627689322685000025000000)
def q11EdgeS003G037082P00AtanArgument : Rat := ((10672202932707740420751 : Rat) / 2682114490150000000000)
theorem q11EdgeS003G037082P00U_exact : q11EdgeS003G037082X - pinnedEdge 0 = q11EdgeS003G037082P00U := by
  have hBridge1 : q11EdgeS003G037082X = N3.frac (11990791805329091982001) (5274355490485406245000) := rfl
  have hBridge2 : pinnedEdge 0 = N3.frac (8) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5274355490485406245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5274355490485406245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((11990791805329091982001 : Int) * 32 - (8 : Int) * 5274355490485406245000) * (5274355490485406245000 : Int) = (10672202932707740420751 : Int) * 5274355490485406245000 * 32 := rfl
  have hBridge7 : (q11EdgeS003G037082X - pinnedEdge 0) = N3.frac (10672202932707740420751) (5274355490485406245000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G037082P00U = N3.frac (10672202932707740420751) (5274355490485406245000) := rfl
  have hInt9 : (5274355490485406245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5274355490485406245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (10672202932707740420751 : Int) * 5274355490485406245000 = (10672202932707740420751 : Int) * 5274355490485406245000 := rfl
  have hBridge12 : (q11EdgeS003G037082X - pinnedEdge 0) = q11EdgeS003G037082P00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G037082P00LogArgument_exact : q11EdgeS003G037082P00U ^ 2 + q11EdgeS003G037082Y ^ 2 = q11EdgeS003G037082P00LogArgument := by
  have hBridge1 : q11EdgeS003G037082P00U = N3.frac (10672202932707740420751) (5274355490485406245000) := rfl
  have hInt2 : (5274355490485406245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5274355490485406245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (27818825840013550286627689322685000025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (10672202932707740420751 : Int) * (10672202932707740420751 : Int) * (27818825840013550286627689322685000025000000 : Int) = (113895915436895695411368368187028802511404001 : Int) * 5274355490485406245000 * 5274355490485406245000 := rfl
  have hBridge6 : (q11EdgeS003G037082P00U * q11EdgeS003G037082P00U) = N3.frac (113895915436895695411368368187028802511404001) (27818825840013550286627689322685000025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G037082P00U ^ 2) = (q11EdgeS003G037082P00U * q11EdgeS003G037082P00U) := pow_two q11EdgeS003G037082P00U
  have hBridge8 : (q11EdgeS003G037082P00U ^ 2) = N3.frac (113895915436895695411368368187028802511404001) (27818825840013550286627689322685000025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((113895915436895695411368368187028802511404001 : Int) * 1112753033600542011465107572907400001 + (287749525530903777880900000000000000 : Int) * 27818825840013550286627689322685000025000000) * (27818825840013550286627689322685000025000000 : Int) = (121089653575168289858390868187028802511404001 : Int) * 27818825840013550286627689322685000025000000 * 1112753033600542011465107572907400001 := rfl
  have hBridge21 : ((q11EdgeS003G037082P00U ^ 2) + (q11EdgeS003G037082Y ^ 2)) = N3.frac (121089653575168289858390868187028802511404001) (27818825840013550286627689322685000025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G037082P00LogArgument = N3.frac (121089653575168289858390868187028802511404001) (27818825840013550286627689322685000025000000) := rfl
  have hInt23 : (27818825840013550286627689322685000025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (27818825840013550286627689322685000025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (121089653575168289858390868187028802511404001 : Int) * 27818825840013550286627689322685000025000000 = (121089653575168289858390868187028802511404001 : Int) * 27818825840013550286627689322685000025000000 := rfl
  have hBridge26 : ((q11EdgeS003G037082P00U ^ 2) + (q11EdgeS003G037082Y ^ 2)) = q11EdgeS003G037082P00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G037082P00AtanArgument_exact : q11EdgeS003G037082P00U / q11EdgeS003G037082Y = q11EdgeS003G037082P00AtanArgument := by
  have hBridge1 : q11EdgeS003G037082P00U = N3.frac (10672202932707740420751) (5274355490485406245000) := rfl
  have hBridge2 : q11EdgeS003G037082Y = N3.frac (536422898030000000) (1054871098097081249) := rfl
  have hInt3 : (5274355490485406245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1054871098097081249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2682114490150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (536422898030000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (10672202932707740420751 : Int) * 1054871098097081249 * (2682114490150000000000 : Int) = (10672202932707740420751 : Int) * 5274355490485406245000 * (536422898030000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G037082P00U / q11EdgeS003G037082Y) = N3.frac (10672202932707740420751) (2682114490150000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G037082P00AtanArgument = N3.frac (10672202932707740420751) (2682114490150000000000) := rfl
  have hInt10 : (2682114490150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2682114490150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (10672202932707740420751 : Int) * 2682114490150000000000 = (10672202932707740420751 : Int) * 2682114490150000000000 := rfl
  have hBridge13 : (q11EdgeS003G037082P00U / q11EdgeS003G037082Y) = q11EdgeS003G037082P00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G037082P00LogK : Int := 2
def q11EdgeS003G037082P00LogDown : Rat := ((598243626793 : Rat) / 549755813888)
def q11EdgeS003G037082P00LogUp : Rat := ((1196487253587 : Rat) / 1099511627776)
def q11EdgeS003G037082P00LogY : Rat := ((48487812905 : Rat) / 1147999440681)
theorem q11EdgeS003G037082P00LogK_exact : logRed q11EdgeS003G037082P00LogArgument = q11EdgeS003G037082P00LogK := by
  have hBridge1 : q11EdgeS003G037082P00LogArgument = N3.frac (121089653575168289858390868187028802511404001) (27818825840013550286627689322685000025000000) := rfl
  have hInt2 : (27818825840013550286627689322685000025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (8108456583753267046773865519016635504596001 : Int) * 121089653575168289858390868187028802511404001 + (-35294451476946210359706516761639853108394032 : Int) * 27818825840013550286627689322685000025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G037082P00LogArgument.num = (121089653575168289858390868187028802511404001 : Int) ∧ q11EdgeS003G037082P00LogArgument.den = (27818825840013550286627689322685000025000000 : Nat) := N3.canonical hInt2 (8108456583753267046773865519016635504596001) (-35294451476946210359706516761639853108394032) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 146 ≤ 121089653575168289858390868187028802511404001 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (121089653575168289858390868187028802511404001 : Nat) < 2 ^ (146 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 121089653575168289858390868187028802511404001 = 146 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 27818825840013550286627689322685000025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (27818825840013550286627689322685000025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 27818825840013550286627689322685000025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (27818825840013550286627689322685000025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (111275303360054201146510757290740000100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (121089653575168289858390868187028802511404001 : Int) * 1 * (111275303360054201146510757290740000100000000 : Int) = (121089653575168289858390868187028802511404001 : Int) * 27818825840013550286627689322685000025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS003G037082P00LogArgument / pow2z (2 : Int)) = N3.frac (121089653575168289858390868187028802511404001) (111275303360054201146510757290740000100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (111275303360054201146510757290740000100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 111275303360054201146510757290740000099999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (121089653575168289858390868187028802511404001 : Int) * 3 ≤ (4 : Int) * 111275303360054201146510757290740000100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 81832252714711935010870424601873592865787997 rfl
  have hBridge42 : (q11EdgeS003G037082P00LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (111275303360054201146510757290740000100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 111275303360054201146510757290740000099999999 rfl
  have hInt45 : (2 : Int) * 111275303360054201146510757290740000100000000 ≤ (121089653575168289858390868187028802511404001 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 140718354005396467282151089979606407334212003 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G037082P00LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (146 : Int) - 144 = 2 := rfl
  have he : (Nat.log2 q11EdgeS003G037082P00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G037082P00LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 121089653575168289858390868187028802511404001 : Int) - (Nat.log2 27818825840013550286627689322685000025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G037082P00LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS003G037082P00LogDown_exact : rdn (q11EdgeS003G037082P00LogArgument / pow2z q11EdgeS003G037082P00LogK) = q11EdgeS003G037082P00LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G037082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G037082P00LogK]
  have hBridge8 : pow2z q11EdgeS003G037082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G037082P00LogArgument = N3.frac (121089653575168289858390868187028802511404001) (27818825840013550286627689322685000025000000) := rfl
  have hInt10 : (27818825840013550286627689322685000025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (111275303360054201146510757290740000100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (121089653575168289858390868187028802511404001 : Int) * 1 * (111275303360054201146510757290740000100000000 : Int) = (121089653575168289858390868187028802511404001 : Int) * 27818825840013550286627689322685000025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G037082P00LogArgument / pow2z q11EdgeS003G037082P00LogK) = N3.frac (121089653575168289858390868187028802511404001) (111275303360054201146510757290740000100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (111275303360054201146510757290740000100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1196487253586 : Int) * 111275303360054201146510757290740000100000000 ≤ (121089653575168289858390868187028802511404001 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 44975525447667614771363829067484584069131776 rfl
  have hInt18 : (121089653575168289858390868187028802511404001 : Int) * 1099511627776 < ((1196487253586 : Int)+1) * 111275303360054201146510757290740000100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 66299777912386586375146928223255416030868223 rfl
  have hBridge19 : (rdn (q11EdgeS003G037082P00LogArgument / pow2z q11EdgeS003G037082P00LogK)) = N3.frac (1196487253586) 1099511627776 := root129_rdn_cert (1196487253586 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G037082P00LogDown = N3.frac (598243626793) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1196487253586 : Int) * 549755813888 = (598243626793 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G037082P00LogArgument / pow2z q11EdgeS003G037082P00LogK)) = q11EdgeS003G037082P00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G037082P00LogUp_exact : rup (q11EdgeS003G037082P00LogArgument / pow2z q11EdgeS003G037082P00LogK) = q11EdgeS003G037082P00LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G037082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G037082P00LogK]
  have hBridge8 : pow2z q11EdgeS003G037082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G037082P00LogArgument = N3.frac (121089653575168289858390868187028802511404001) (27818825840013550286627689322685000025000000) := rfl
  have hInt10 : (27818825840013550286627689322685000025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (111275303360054201146510757290740000100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (121089653575168289858390868187028802511404001 : Int) * 1 * (111275303360054201146510757290740000100000000 : Int) = (121089653575168289858390868187028802511404001 : Int) * 27818825840013550286627689322685000025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G037082P00LogArgument / pow2z q11EdgeS003G037082P00LogK) = N3.frac (121089653575168289858390868187028802511404001) (111275303360054201146510757290740000100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (111275303360054201146510757290740000100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1196487253587 : Int)-1) * 111275303360054201146510757290740000100000000 < (121089653575168289858390868187028802511404001 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 44975525447667614771363829067484584069131775 rfl
  have hInt18 : (121089653575168289858390868187028802511404001 : Int) * 1099511627776 ≤ (1196487253587 : Int) * 111275303360054201146510757290740000100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 66299777912386586375146928223255416030868224 rfl
  have hBridge19 : (rup (q11EdgeS003G037082P00LogArgument / pow2z q11EdgeS003G037082P00LogK)) = N3.frac (1196487253587) 1099511627776 := root129_rup_cert (1196487253587 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G037082P00LogUp = N3.frac (1196487253587) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1196487253587 : Int) * 1099511627776 = (1196487253587 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G037082P00LogArgument / pow2z q11EdgeS003G037082P00LogK)) = q11EdgeS003G037082P00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G037082P00LogY_exact : logCoordinate q11EdgeS003G037082P00LogDown = q11EdgeS003G037082P00LogY := by
  have hBridge1 : q11EdgeS003G037082P00LogDown = N3.frac (598243626793) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((598243626793 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (48487812905 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS003G037082P00LogDown - (1 : Rat)) = N3.frac (48487812905) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((598243626793 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1147999440681 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS003G037082P00LogDown + (1 : Rat)) = N3.frac (1147999440681) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1147999440681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1147999440681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (48487812905 : Int) * 549755813888 * (1147999440681 : Int) = (48487812905 : Int) * 549755813888 * (1147999440681 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G037082P00LogDown - (1 : Rat)) / (q11EdgeS003G037082P00LogDown + (1 : Rat))) = N3.frac (48487812905) (1147999440681) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G037082P00LogDown = ((q11EdgeS003G037082P00LogDown - (1 : Rat)) / (q11EdgeS003G037082P00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G037082P00LogDown = N3.frac (48487812905) (1147999440681) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G037082P00LogY = N3.frac (48487812905) (1147999440681) := rfl
  have hInt23 : (1147999440681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1147999440681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (48487812905 : Int) * 1147999440681 = (48487812905 : Int) * 1147999440681 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G037082P00LogDown = q11EdgeS003G037082P00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G037082P00LogH0 : Rat := ((43759051756563816837968625968989370454806974700027610966498831077240424179658671909026752630419587991151379252258906583236 : Rat) / 43733018096395233028087781226872525194689728924828852977039392924280689585156674657764696108439825945646299320865860802811)
def q11EdgeS003G037082P00LogH1 : Rat := ((11073120881721835213822646103493088274315209028955547894974608520011368868652751083714876531411897 : Rat) / 33183798448824917900816904259027854660068743058126520795704447970053910297353845238013128234511051)
def q11EdgeS003G037082P00LogH2 : Rat := ((25211376514768409113781251255109612797713206232551957633271563750343610016 : Rat) / 125896236690671063770065547056846486732033857931262229369663591694968104455)
def q11EdgeS003G037082P00LogH3 : Rat := ((19132091152590444679410707888700333815574109611031 : Rat) / 133738802760891465775147622102085857311172270734317)
def q11EdgeS003G037082P00LogH4 : Rat := ((1613121053982841086225844 : Rat) / 14496929873842777215181371)
def q11EdgeS003G037082P00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G037082P00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G037082P00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G037082P00LogP1 : Rat := ((2351068000310284539025 : Rat) / 1317902715803888837743761)
def q11EdgeS003G037082P00LogP2 : Rat := ((5527520742083000101289133895157956747950625 : Rat) / 1736867568323265789287631455871244900145094425121)
def q11EdgeS003G037082P00LogP3 : Rat := ((12995577137762699107545991053338754274391369306598747791585640625 : Rat) / 2289022485284928432183009946488117940582433780568404170357519848999420081)
def q11EdgeS003G037082P00LogP4 : Rat := ((30553485554157800126934466106215725067356757410123779160604195282091887275137437890625 : Rat) / 3016708949893174354619718569002532241824431187102410981427677088186719117941258658001193475864641)
def q11EdgeS003G037082P00LogP5 : Rat := ((71833322184322945009610411043902339604811949870435821771782393878516183405767786907494220759412146494140625 : Rat) / 3975728917854112093462525566079320472244520811348077543367217538570971780468788605251336009858165995058754483715078254801)
def q11EdgeS003G037082P00LogP6 : Rat := ((168885025143540546938451680946202776355604027839383883158700476645479845124638035048089634899175871039871994242420193691650390625 : Rat) / 5239623938139990400846599016446165600870189182885294292848145737770648002408366705887757313856939009300049637355374205672843675893375874306046561)
theorem q11EdgeS003G037082P00LogH6_exact : hsum (q11EdgeS003G037082P00LogY ^ 2) 6 0 = q11EdgeS003G037082P00LogH6 := by
  have hBridge1 : q11EdgeS003G037082P00LogY = N3.frac (48487812905) (1147999440681) := rfl
  have hInt2 : (1147999440681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1147999440681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1317902715803888837743761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (48487812905 : Int) * (48487812905 : Int) * (1317902715803888837743761 : Int) = (2351068000310284539025 : Int) * 1147999440681 * 1147999440681 := rfl
  have hBridge6 : (q11EdgeS003G037082P00LogY * q11EdgeS003G037082P00LogY) = N3.frac (2351068000310284539025) (1317902715803888837743761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G037082P00LogY ^ 2) = (q11EdgeS003G037082P00LogY * q11EdgeS003G037082P00LogY) := pow_two q11EdgeS003G037082P00LogY
  have hBridge8 : (q11EdgeS003G037082P00LogY ^ 2) = N3.frac (2351068000310284539025) (1317902715803888837743761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G037082P00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G037082P00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G037082P00LogH5_exact : hsum (q11EdgeS003G037082P00LogY ^ 2) 5 1 = q11EdgeS003G037082P00LogH5 := by
  have hBridge1 : q11EdgeS003G037082P00LogY = N3.frac (48487812905) (1147999440681) := rfl
  have hInt2 : (1147999440681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1147999440681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1317902715803888837743761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (48487812905 : Int) * (48487812905 : Int) * (1317902715803888837743761 : Int) = (2351068000310284539025 : Int) * 1147999440681 * 1147999440681 := rfl
  have hBridge6 : (q11EdgeS003G037082P00LogY * q11EdgeS003G037082P00LogY) = N3.frac (2351068000310284539025) (1317902715803888837743761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G037082P00LogY ^ 2) = (q11EdgeS003G037082P00LogY * q11EdgeS003G037082P00LogY) := pow_two q11EdgeS003G037082P00LogY
  have hBridge8 : (q11EdgeS003G037082P00LogY ^ 2) = N3.frac (2351068000310284539025) (1317902715803888837743761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G037082P00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G037082P00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1317902715803888837743761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2351068000310284539025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1317902715803888837743761 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G037082P00LogY ^ 2) * q11EdgeS003G037082P00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G037082P00LogY ^ 2) * q11EdgeS003G037082P00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G037082P00LogY ^ 2) * q11EdgeS003G037082P00LogH6)) = q11EdgeS003G037082P00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G037082P00LogY ^ 2) 5 0 q11EdgeS003G037082P00LogH6 q11EdgeS003G037082P00LogH5 q11EdgeS003G037082P00LogH6_exact hBridge32
theorem q11EdgeS003G037082P00LogH4_exact : hsum (q11EdgeS003G037082P00LogY ^ 2) 4 2 = q11EdgeS003G037082P00LogH4 := by
  have hBridge1 : q11EdgeS003G037082P00LogY = N3.frac (48487812905) (1147999440681) := rfl
  have hInt2 : (1147999440681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1147999440681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1317902715803888837743761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (48487812905 : Int) * (48487812905 : Int) * (1317902715803888837743761 : Int) = (2351068000310284539025 : Int) * 1147999440681 * 1147999440681 := rfl
  have hBridge6 : (q11EdgeS003G037082P00LogY * q11EdgeS003G037082P00LogY) = N3.frac (2351068000310284539025) (1317902715803888837743761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G037082P00LogY ^ 2) = (q11EdgeS003G037082P00LogY * q11EdgeS003G037082P00LogY) := pow_two q11EdgeS003G037082P00LogY
  have hBridge8 : (q11EdgeS003G037082P00LogY ^ 2) = N3.frac (2351068000310284539025) (1317902715803888837743761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G037082P00LogH4 = N3.frac (1613121053982841086225844) (14496929873842777215181371) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G037082P00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1317902715803888837743761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (14496929873842777215181371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2351068000310284539025 : Int) * (1 : Int) * (14496929873842777215181371 : Int) = (2351068000310284539025 : Int) * 1317902715803888837743761 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G037082P00LogY ^ 2) * q11EdgeS003G037082P00LogH5) = N3.frac (2351068000310284539025) (14496929873842777215181371) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (14496929873842777215181371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (14496929873842777215181371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 14496929873842777215181371 + (2351068000310284539025 : Int) * 9) * (14496929873842777215181371 : Int) = (1613121053982841086225844 : Int) * 9 * 14496929873842777215181371 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G037082P00LogY ^ 2) * q11EdgeS003G037082P00LogH5)) = N3.frac (1613121053982841086225844) (14496929873842777215181371) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (14496929873842777215181371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (14496929873842777215181371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1613121053982841086225844 : Int) * 14496929873842777215181371 = (1613121053982841086225844 : Int) * 14496929873842777215181371 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G037082P00LogY ^ 2) * q11EdgeS003G037082P00LogH5)) = q11EdgeS003G037082P00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G037082P00LogY ^ 2) 4 1 q11EdgeS003G037082P00LogH5 q11EdgeS003G037082P00LogH4 q11EdgeS003G037082P00LogH5_exact hBridge32
theorem q11EdgeS003G037082P00LogH3_exact : hsum (q11EdgeS003G037082P00LogY ^ 2) 3 3 = q11EdgeS003G037082P00LogH3 := by
  have hBridge1 : q11EdgeS003G037082P00LogY = N3.frac (48487812905) (1147999440681) := rfl
  have hInt2 : (1147999440681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1147999440681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1317902715803888837743761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (48487812905 : Int) * (48487812905 : Int) * (1317902715803888837743761 : Int) = (2351068000310284539025 : Int) * 1147999440681 * 1147999440681 := rfl
  have hBridge6 : (q11EdgeS003G037082P00LogY * q11EdgeS003G037082P00LogY) = N3.frac (2351068000310284539025) (1317902715803888837743761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G037082P00LogY ^ 2) = (q11EdgeS003G037082P00LogY * q11EdgeS003G037082P00LogY) := pow_two q11EdgeS003G037082P00LogY
  have hBridge8 : (q11EdgeS003G037082P00LogY ^ 2) = N3.frac (2351068000310284539025) (1317902715803888837743761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G037082P00LogH3 = N3.frac (19132091152590444679410707888700333815574109611031) (133738802760891465775147622102085857311172270734317) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G037082P00LogH4 = N3.frac (1613121053982841086225844) (14496929873842777215181371) := rfl
  have hInt19 : (1317902715803888837743761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (14496929873842777215181371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (19105543251555923682163946014583693901596038676331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2351068000310284539025 : Int) * (1613121053982841086225844 : Int) * (19105543251555923682163946014583693901596038676331 : Int) = (3792557290645856749537410588091416282581562100 : Int) * 1317902715803888837743761 * 14496929873842777215181371 := rfl
  have hBridge23 : ((q11EdgeS003G037082P00LogY ^ 2) * q11EdgeS003G037082P00LogH4) = N3.frac (3792557290645856749537410588091416282581562100) (19105543251555923682163946014583693901596038676331) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (19105543251555923682163946014583693901596038676331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (133738802760891465775147622102085857311172270734317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 19105543251555923682163946014583693901596038676331 + (3792557290645856749537410588091416282581562100 : Int) * 7) * (133738802760891465775147622102085857311172270734317 : Int) = (19132091152590444679410707888700333815574109611031 : Int) * 7 * 19105543251555923682163946014583693901596038676331 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G037082P00LogY ^ 2) * q11EdgeS003G037082P00LogH4)) = N3.frac (19132091152590444679410707888700333815574109611031) (133738802760891465775147622102085857311172270734317) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (133738802760891465775147622102085857311172270734317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (133738802760891465775147622102085857311172270734317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (19132091152590444679410707888700333815574109611031 : Int) * 133738802760891465775147622102085857311172270734317 = (19132091152590444679410707888700333815574109611031 : Int) * 133738802760891465775147622102085857311172270734317 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G037082P00LogY ^ 2) * q11EdgeS003G037082P00LogH4)) = q11EdgeS003G037082P00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G037082P00LogY ^ 2) 3 2 q11EdgeS003G037082P00LogH4 q11EdgeS003G037082P00LogH3 q11EdgeS003G037082P00LogH4_exact hBridge32
theorem q11EdgeS003G037082P00LogH2_exact : hsum (q11EdgeS003G037082P00LogY ^ 2) 2 4 = q11EdgeS003G037082P00LogH2 := by
  have hBridge1 : q11EdgeS003G037082P00LogY = N3.frac (48487812905) (1147999440681) := rfl
  have hInt2 : (1147999440681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1147999440681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1317902715803888837743761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (48487812905 : Int) * (48487812905 : Int) * (1317902715803888837743761 : Int) = (2351068000310284539025 : Int) * 1147999440681 * 1147999440681 := rfl
  have hBridge6 : (q11EdgeS003G037082P00LogY * q11EdgeS003G037082P00LogY) = N3.frac (2351068000310284539025) (1317902715803888837743761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G037082P00LogY ^ 2) = (q11EdgeS003G037082P00LogY * q11EdgeS003G037082P00LogY) := pow_two q11EdgeS003G037082P00LogY
  have hBridge8 : (q11EdgeS003G037082P00LogY ^ 2) = N3.frac (2351068000310284539025) (1317902715803888837743761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G037082P00LogH2 = N3.frac (25211376514768409113781251255109612797713206232551957633271563750343610016) (125896236690671063770065547056846486732033857931262229369663591694968104455) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G037082P00LogH3 = N3.frac (19132091152590444679410707888700333815574109611031) (133738802760891465775147622102085857311172270734317) := rfl
  have hInt19 : (1317902715803888837743761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (133738802760891465775147622102085857311172270734317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (25179247338134212754013109411369297346406771586252445873932718338993620891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2351068000310284539025 : Int) * (19132091152590444679410707888700333815574109611031 : Int) * (25179247338134212754013109411369297346406771586252445873932718338993620891 : Int) = (6425835326839271953628368748063090261286929259902351867769082269997825 : Int) * 1317902715803888837743761 * 133738802760891465775147622102085857311172270734317 := rfl
  have hBridge23 : ((q11EdgeS003G037082P00LogY ^ 2) * q11EdgeS003G037082P00LogH3) = N3.frac (6425835326839271953628368748063090261286929259902351867769082269997825) (25179247338134212754013109411369297346406771586252445873932718338993620891) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (25179247338134212754013109411369297346406771586252445873932718338993620891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (125896236690671063770065547056846486732033857931262229369663591694968104455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 25179247338134212754013109411369297346406771586252445873932718338993620891 + (6425835326839271953628368748063090261286929259902351867769082269997825 : Int) * 5) * (125896236690671063770065547056846486732033857931262229369663591694968104455 : Int) = (25211376514768409113781251255109612797713206232551957633271563750343610016 : Int) * 5 * 25179247338134212754013109411369297346406771586252445873932718338993620891 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G037082P00LogY ^ 2) * q11EdgeS003G037082P00LogH3)) = N3.frac (25211376514768409113781251255109612797713206232551957633271563750343610016) (125896236690671063770065547056846486732033857931262229369663591694968104455) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (125896236690671063770065547056846486732033857931262229369663591694968104455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (125896236690671063770065547056846486732033857931262229369663591694968104455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (25211376514768409113781251255109612797713206232551957633271563750343610016 : Int) * 125896236690671063770065547056846486732033857931262229369663591694968104455 = (25211376514768409113781251255109612797713206232551957633271563750343610016 : Int) * 125896236690671063770065547056846486732033857931262229369663591694968104455 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G037082P00LogY ^ 2) * q11EdgeS003G037082P00LogH3)) = q11EdgeS003G037082P00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G037082P00LogY ^ 2) 2 3 q11EdgeS003G037082P00LogH3 q11EdgeS003G037082P00LogH2 q11EdgeS003G037082P00LogH3_exact hBridge32
theorem q11EdgeS003G037082P00LogH1_exact : hsum (q11EdgeS003G037082P00LogY ^ 2) 1 5 = q11EdgeS003G037082P00LogH1 := by
  have hBridge1 : q11EdgeS003G037082P00LogY = N3.frac (48487812905) (1147999440681) := rfl
  have hInt2 : (1147999440681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1147999440681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1317902715803888837743761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (48487812905 : Int) * (48487812905 : Int) * (1317902715803888837743761 : Int) = (2351068000310284539025 : Int) * 1147999440681 * 1147999440681 := rfl
  have hBridge6 : (q11EdgeS003G037082P00LogY * q11EdgeS003G037082P00LogY) = N3.frac (2351068000310284539025) (1317902715803888837743761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G037082P00LogY ^ 2) = (q11EdgeS003G037082P00LogY * q11EdgeS003G037082P00LogY) := pow_two q11EdgeS003G037082P00LogY
  have hBridge8 : (q11EdgeS003G037082P00LogY ^ 2) = N3.frac (2351068000310284539025) (1317902715803888837743761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G037082P00LogH1 = N3.frac (11073120881721835213822646103493088274315209028955547894974608520011368868652751083714876531411897) (33183798448824917900816904259027854660068743058126520795704447970053910297353845238013128234511051) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G037082P00LogH2 = N3.frac (25211376514768409113781251255109612797713206232551957633271563750343610016) (125896236690671063770065547056846486732033857931262229369663591694968104455) := rfl
  have hInt19 : (1317902715803888837743761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (125896236690671063770065547056846486732033857931262229369663591694968104455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (33183798448824917900816904259027854660068743058126520795704447970053910297353845238013128234511051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2351068000310284539025 : Int) * (25211376514768409113781251255109612797713206232551957633271563750343610016 : Int) * (33183798448824917900816904259027854660068743058126520795704447970053910297353845238013128234511051 : Int) = (11854732113529246883678017150470054292294676246707629739792529993398769534802671043833786574880 : Int) * 1317902715803888837743761 * 125896236690671063770065547056846486732033857931262229369663591694968104455 := rfl
  have hBridge23 : ((q11EdgeS003G037082P00LogY ^ 2) * q11EdgeS003G037082P00LogH2) = N3.frac (11854732113529246883678017150470054292294676246707629739792529993398769534802671043833786574880) (33183798448824917900816904259027854660068743058126520795704447970053910297353845238013128234511051) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (33183798448824917900816904259027854660068743058126520795704447970053910297353845238013128234511051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (33183798448824917900816904259027854660068743058126520795704447970053910297353845238013128234511051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 33183798448824917900816904259027854660068743058126520795704447970053910297353845238013128234511051 + (11854732113529246883678017150470054292294676246707629739792529993398769534802671043833786574880 : Int) * 3) * (33183798448824917900816904259027854660068743058126520795704447970053910297353845238013128234511051 : Int) = (11073120881721835213822646103493088274315209028955547894974608520011368868652751083714876531411897 : Int) * 3 * 33183798448824917900816904259027854660068743058126520795704447970053910297353845238013128234511051 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G037082P00LogY ^ 2) * q11EdgeS003G037082P00LogH2)) = N3.frac (11073120881721835213822646103493088274315209028955547894974608520011368868652751083714876531411897) (33183798448824917900816904259027854660068743058126520795704447970053910297353845238013128234511051) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (33183798448824917900816904259027854660068743058126520795704447970053910297353845238013128234511051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (33183798448824917900816904259027854660068743058126520795704447970053910297353845238013128234511051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11073120881721835213822646103493088274315209028955547894974608520011368868652751083714876531411897 : Int) * 33183798448824917900816904259027854660068743058126520795704447970053910297353845238013128234511051 = (11073120881721835213822646103493088274315209028955547894974608520011368868652751083714876531411897 : Int) * 33183798448824917900816904259027854660068743058126520795704447970053910297353845238013128234511051 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G037082P00LogY ^ 2) * q11EdgeS003G037082P00LogH2)) = q11EdgeS003G037082P00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G037082P00LogY ^ 2) 1 4 q11EdgeS003G037082P00LogH2 q11EdgeS003G037082P00LogH1 q11EdgeS003G037082P00LogH2_exact hBridge32
theorem q11EdgeS003G037082P00LogH0_exact : hsum (q11EdgeS003G037082P00LogY ^ 2) 0 6 = q11EdgeS003G037082P00LogH0 := by
  have hBridge1 : q11EdgeS003G037082P00LogY = N3.frac (48487812905) (1147999440681) := rfl
  have hInt2 : (1147999440681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1147999440681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1317902715803888837743761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (48487812905 : Int) * (48487812905 : Int) * (1317902715803888837743761 : Int) = (2351068000310284539025 : Int) * 1147999440681 * 1147999440681 := rfl
  have hBridge6 : (q11EdgeS003G037082P00LogY * q11EdgeS003G037082P00LogY) = N3.frac (2351068000310284539025) (1317902715803888837743761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G037082P00LogY ^ 2) = (q11EdgeS003G037082P00LogY * q11EdgeS003G037082P00LogY) := pow_two q11EdgeS003G037082P00LogY
  have hBridge8 : (q11EdgeS003G037082P00LogY ^ 2) = N3.frac (2351068000310284539025) (1317902715803888837743761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G037082P00LogH0 = N3.frac (43759051756563816837968625968989370454806974700027610966498831077240424179658671909026752630419587991151379252258906583236) (43733018096395233028087781226872525194689728924828852977039392924280689585156674657764696108439825945646299320865860802811) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G037082P00LogH1 = N3.frac (11073120881721835213822646103493088274315209028955547894974608520011368868652751083714876531411897) (33183798448824917900816904259027854660068743058126520795704447970053910297353845238013128234511051) := rfl
  have hInt19 : (1317902715803888837743761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (33183798448824917900816904259027854660068743058126520795704447970053910297353845238013128234511051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (43733018096395233028087781226872525194689728924828852977039392924280689585156674657764696108439825945646299320865860802811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2351068000310284539025 : Int) * (11073120881721835213822646103493088274315209028955547894974608520011368868652751083714876531411897 : Int) * (43733018096395233028087781226872525194689728924828852977039392924280689585156674657764696108439825945646299320865860802811 : Int) = (26033660168583809880844742116845260117245775198757989459438152959734594501997251262056521979762045505079931393045780425 : Int) * 1317902715803888837743761 * 33183798448824917900816904259027854660068743058126520795704447970053910297353845238013128234511051 := rfl
  have hBridge23 : ((q11EdgeS003G037082P00LogY ^ 2) * q11EdgeS003G037082P00LogH1) = N3.frac (26033660168583809880844742116845260117245775198757989459438152959734594501997251262056521979762045505079931393045780425) (43733018096395233028087781226872525194689728924828852977039392924280689585156674657764696108439825945646299320865860802811) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (43733018096395233028087781226872525194689728924828852977039392924280689585156674657764696108439825945646299320865860802811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (43733018096395233028087781226872525194689728924828852977039392924280689585156674657764696108439825945646299320865860802811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 43733018096395233028087781226872525194689728924828852977039392924280689585156674657764696108439825945646299320865860802811 + (26033660168583809880844742116845260117245775198757989459438152959734594501997251262056521979762045505079931393045780425 : Int) * 1) * (43733018096395233028087781226872525194689728924828852977039392924280689585156674657764696108439825945646299320865860802811 : Int) = (43759051756563816837968625968989370454806974700027610966498831077240424179658671909026752630419587991151379252258906583236 : Int) * 1 * 43733018096395233028087781226872525194689728924828852977039392924280689585156674657764696108439825945646299320865860802811 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G037082P00LogY ^ 2) * q11EdgeS003G037082P00LogH1)) = N3.frac (43759051756563816837968625968989370454806974700027610966498831077240424179658671909026752630419587991151379252258906583236) (43733018096395233028087781226872525194689728924828852977039392924280689585156674657764696108439825945646299320865860802811) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (43733018096395233028087781226872525194689728924828852977039392924280689585156674657764696108439825945646299320865860802811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (43733018096395233028087781226872525194689728924828852977039392924280689585156674657764696108439825945646299320865860802811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (43759051756563816837968625968989370454806974700027610966498831077240424179658671909026752630419587991151379252258906583236 : Int) * 43733018096395233028087781226872525194689728924828852977039392924280689585156674657764696108439825945646299320865860802811 = (43759051756563816837968625968989370454806974700027610966498831077240424179658671909026752630419587991151379252258906583236 : Int) * 43733018096395233028087781226872525194689728924828852977039392924280689585156674657764696108439825945646299320865860802811 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G037082P00LogY ^ 2) * q11EdgeS003G037082P00LogH1)) = q11EdgeS003G037082P00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G037082P00LogY ^ 2) 0 5 q11EdgeS003G037082P00LogH1 q11EdgeS003G037082P00LogH0 q11EdgeS003G037082P00LogH1_exact hBridge32
theorem q11EdgeS003G037082P00LogP0_exact : (q11EdgeS003G037082P00LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G037082P00LogP0 := by
  have hBridge1 : q11EdgeS003G037082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G037082P00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G037082P00LogP1_exact : (q11EdgeS003G037082P00LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G037082P00LogP1 := by
  have hBridge1 : q11EdgeS003G037082P00LogP1 = N3.frac (2351068000310284539025) (1317902715803888837743761) := rfl
  have hBridge2 : q11EdgeS003G037082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G037082P00LogY = N3.frac (48487812905) (1147999440681) := rfl
  have hInt4 : (1147999440681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1147999440681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1317902715803888837743761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (48487812905 : Int) * (48487812905 : Int) * (1317902715803888837743761 : Int) = (2351068000310284539025 : Int) * 1147999440681 * 1147999440681 := rfl
  have hBridge8 : (q11EdgeS003G037082P00LogY * q11EdgeS003G037082P00LogY) = N3.frac (2351068000310284539025) (1317902715803888837743761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G037082P00LogY ^ 2) = (q11EdgeS003G037082P00LogY * q11EdgeS003G037082P00LogY) := pow_two q11EdgeS003G037082P00LogY
  have hBridge10 : (q11EdgeS003G037082P00LogY ^ 2) = N3.frac (2351068000310284539025) (1317902715803888837743761) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1317902715803888837743761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1317902715803888837743761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (2351068000310284539025 : Int) * (1317902715803888837743761 : Int) = (2351068000310284539025 : Int) * 1 * 1317902715803888837743761 := rfl
  have hBridge15 : (q11EdgeS003G037082P00LogP0 * (q11EdgeS003G037082P00LogY ^ 2)) = N3.frac (2351068000310284539025) (1317902715803888837743761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1317902715803888837743761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1317902715803888837743761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2351068000310284539025 : Int) * 1317902715803888837743761 = (2351068000310284539025 : Int) * 1317902715803888837743761 := rfl
  have hBridge19 : (q11EdgeS003G037082P00LogP0 * (q11EdgeS003G037082P00LogY ^ 2)) = q11EdgeS003G037082P00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G037082P00LogY ^ 2) 0 q11EdgeS003G037082P00LogP0 q11EdgeS003G037082P00LogP1 q11EdgeS003G037082P00LogP0_exact hBridge19
theorem q11EdgeS003G037082P00LogP2_exact : (q11EdgeS003G037082P00LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G037082P00LogP2 := by
  have hBridge1 : q11EdgeS003G037082P00LogP2 = N3.frac (5527520742083000101289133895157956747950625) (1736867568323265789287631455871244900145094425121) := rfl
  have hBridge2 : q11EdgeS003G037082P00LogP1 = N3.frac (2351068000310284539025) (1317902715803888837743761) := rfl
  have hBridge3 : q11EdgeS003G037082P00LogY = N3.frac (48487812905) (1147999440681) := rfl
  have hInt4 : (1147999440681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1147999440681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1317902715803888837743761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (48487812905 : Int) * (48487812905 : Int) * (1317902715803888837743761 : Int) = (2351068000310284539025 : Int) * 1147999440681 * 1147999440681 := rfl
  have hBridge8 : (q11EdgeS003G037082P00LogY * q11EdgeS003G037082P00LogY) = N3.frac (2351068000310284539025) (1317902715803888837743761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G037082P00LogY ^ 2) = (q11EdgeS003G037082P00LogY * q11EdgeS003G037082P00LogY) := pow_two q11EdgeS003G037082P00LogY
  have hBridge10 : (q11EdgeS003G037082P00LogY ^ 2) = N3.frac (2351068000310284539025) (1317902715803888837743761) := hBridge9.trans hBridge8
  have hInt11 : (1317902715803888837743761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1317902715803888837743761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1736867568323265789287631455871244900145094425121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2351068000310284539025 : Int) * (2351068000310284539025 : Int) * (1736867568323265789287631455871244900145094425121 : Int) = (5527520742083000101289133895157956747950625 : Int) * 1317902715803888837743761 * 1317902715803888837743761 := rfl
  have hBridge15 : (q11EdgeS003G037082P00LogP1 * (q11EdgeS003G037082P00LogY ^ 2)) = N3.frac (5527520742083000101289133895157956747950625) (1736867568323265789287631455871244900145094425121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1736867568323265789287631455871244900145094425121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1736867568323265789287631455871244900145094425121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5527520742083000101289133895157956747950625 : Int) * 1736867568323265789287631455871244900145094425121 = (5527520742083000101289133895157956747950625 : Int) * 1736867568323265789287631455871244900145094425121 := rfl
  have hBridge19 : (q11EdgeS003G037082P00LogP1 * (q11EdgeS003G037082P00LogY ^ 2)) = q11EdgeS003G037082P00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G037082P00LogY ^ 2) 1 q11EdgeS003G037082P00LogP1 q11EdgeS003G037082P00LogP2 q11EdgeS003G037082P00LogP1_exact hBridge19
theorem q11EdgeS003G037082P00LogP3_exact : (q11EdgeS003G037082P00LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G037082P00LogP3 := by
  have hBridge1 : q11EdgeS003G037082P00LogP3 = N3.frac (12995577137762699107545991053338754274391369306598747791585640625) (2289022485284928432183009946488117940582433780568404170357519848999420081) := rfl
  have hBridge2 : q11EdgeS003G037082P00LogP2 = N3.frac (5527520742083000101289133895157956747950625) (1736867568323265789287631455871244900145094425121) := rfl
  have hBridge3 : q11EdgeS003G037082P00LogY = N3.frac (48487812905) (1147999440681) := rfl
  have hInt4 : (1147999440681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1147999440681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1317902715803888837743761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (48487812905 : Int) * (48487812905 : Int) * (1317902715803888837743761 : Int) = (2351068000310284539025 : Int) * 1147999440681 * 1147999440681 := rfl
  have hBridge8 : (q11EdgeS003G037082P00LogY * q11EdgeS003G037082P00LogY) = N3.frac (2351068000310284539025) (1317902715803888837743761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G037082P00LogY ^ 2) = (q11EdgeS003G037082P00LogY * q11EdgeS003G037082P00LogY) := pow_two q11EdgeS003G037082P00LogY
  have hBridge10 : (q11EdgeS003G037082P00LogY ^ 2) = N3.frac (2351068000310284539025) (1317902715803888837743761) := hBridge9.trans hBridge8
  have hInt11 : (1736867568323265789287631455871244900145094425121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1317902715803888837743761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2289022485284928432183009946488117940582433780568404170357519848999420081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5527520742083000101289133895157956747950625 : Int) * (2351068000310284539025 : Int) * (2289022485284928432183009946488117940582433780568404170357519848999420081 : Int) = (12995577137762699107545991053338754274391369306598747791585640625 : Int) * 1736867568323265789287631455871244900145094425121 * 1317902715803888837743761 := rfl
  have hBridge15 : (q11EdgeS003G037082P00LogP2 * (q11EdgeS003G037082P00LogY ^ 2)) = N3.frac (12995577137762699107545991053338754274391369306598747791585640625) (2289022485284928432183009946488117940582433780568404170357519848999420081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2289022485284928432183009946488117940582433780568404170357519848999420081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2289022485284928432183009946488117940582433780568404170357519848999420081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (12995577137762699107545991053338754274391369306598747791585640625 : Int) * 2289022485284928432183009946488117940582433780568404170357519848999420081 = (12995577137762699107545991053338754274391369306598747791585640625 : Int) * 2289022485284928432183009946488117940582433780568404170357519848999420081 := rfl
  have hBridge19 : (q11EdgeS003G037082P00LogP2 * (q11EdgeS003G037082P00LogY ^ 2)) = q11EdgeS003G037082P00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G037082P00LogY ^ 2) 2 q11EdgeS003G037082P00LogP2 q11EdgeS003G037082P00LogP3 q11EdgeS003G037082P00LogP2_exact hBridge19
theorem q11EdgeS003G037082P00LogP4_exact : (q11EdgeS003G037082P00LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G037082P00LogP4 := by
  have hBridge1 : q11EdgeS003G037082P00LogP4 = N3.frac (30553485554157800126934466106215725067356757410123779160604195282091887275137437890625) (3016708949893174354619718569002532241824431187102410981427677088186719117941258658001193475864641) := rfl
  have hBridge2 : q11EdgeS003G037082P00LogP3 = N3.frac (12995577137762699107545991053338754274391369306598747791585640625) (2289022485284928432183009946488117940582433780568404170357519848999420081) := rfl
  have hBridge3 : q11EdgeS003G037082P00LogY = N3.frac (48487812905) (1147999440681) := rfl
  have hInt4 : (1147999440681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1147999440681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1317902715803888837743761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (48487812905 : Int) * (48487812905 : Int) * (1317902715803888837743761 : Int) = (2351068000310284539025 : Int) * 1147999440681 * 1147999440681 := rfl
  have hBridge8 : (q11EdgeS003G037082P00LogY * q11EdgeS003G037082P00LogY) = N3.frac (2351068000310284539025) (1317902715803888837743761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G037082P00LogY ^ 2) = (q11EdgeS003G037082P00LogY * q11EdgeS003G037082P00LogY) := pow_two q11EdgeS003G037082P00LogY
  have hBridge10 : (q11EdgeS003G037082P00LogY ^ 2) = N3.frac (2351068000310284539025) (1317902715803888837743761) := hBridge9.trans hBridge8
  have hInt11 : (2289022485284928432183009946488117940582433780568404170357519848999420081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1317902715803888837743761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3016708949893174354619718569002532241824431187102410981427677088186719117941258658001193475864641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (12995577137762699107545991053338754274391369306598747791585640625 : Int) * (2351068000310284539025 : Int) * (3016708949893174354619718569002532241824431187102410981427677088186719117941258658001193475864641 : Int) = (30553485554157800126934466106215725067356757410123779160604195282091887275137437890625 : Int) * 2289022485284928432183009946488117940582433780568404170357519848999420081 * 1317902715803888837743761 := rfl
  have hBridge15 : (q11EdgeS003G037082P00LogP3 * (q11EdgeS003G037082P00LogY ^ 2)) = N3.frac (30553485554157800126934466106215725067356757410123779160604195282091887275137437890625) (3016708949893174354619718569002532241824431187102410981427677088186719117941258658001193475864641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3016708949893174354619718569002532241824431187102410981427677088186719117941258658001193475864641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3016708949893174354619718569002532241824431187102410981427677088186719117941258658001193475864641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (30553485554157800126934466106215725067356757410123779160604195282091887275137437890625 : Int) * 3016708949893174354619718569002532241824431187102410981427677088186719117941258658001193475864641 = (30553485554157800126934466106215725067356757410123779160604195282091887275137437890625 : Int) * 3016708949893174354619718569002532241824431187102410981427677088186719117941258658001193475864641 := rfl
  have hBridge19 : (q11EdgeS003G037082P00LogP3 * (q11EdgeS003G037082P00LogY ^ 2)) = q11EdgeS003G037082P00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G037082P00LogY ^ 2) 3 q11EdgeS003G037082P00LogP3 q11EdgeS003G037082P00LogP4 q11EdgeS003G037082P00LogP3_exact hBridge19
theorem q11EdgeS003G037082P00LogP5_exact : (q11EdgeS003G037082P00LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G037082P00LogP5 := by
  have hBridge1 : q11EdgeS003G037082P00LogP5 = N3.frac (71833322184322945009610411043902339604811949870435821771782393878516183405767786907494220759412146494140625) (3975728917854112093462525566079320472244520811348077543367217538570971780468788605251336009858165995058754483715078254801) := rfl
  have hBridge2 : q11EdgeS003G037082P00LogP4 = N3.frac (30553485554157800126934466106215725067356757410123779160604195282091887275137437890625) (3016708949893174354619718569002532241824431187102410981427677088186719117941258658001193475864641) := rfl
  have hBridge3 : q11EdgeS003G037082P00LogY = N3.frac (48487812905) (1147999440681) := rfl
  have hInt4 : (1147999440681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1147999440681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1317902715803888837743761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (48487812905 : Int) * (48487812905 : Int) * (1317902715803888837743761 : Int) = (2351068000310284539025 : Int) * 1147999440681 * 1147999440681 := rfl
  have hBridge8 : (q11EdgeS003G037082P00LogY * q11EdgeS003G037082P00LogY) = N3.frac (2351068000310284539025) (1317902715803888837743761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G037082P00LogY ^ 2) = (q11EdgeS003G037082P00LogY * q11EdgeS003G037082P00LogY) := pow_two q11EdgeS003G037082P00LogY
  have hBridge10 : (q11EdgeS003G037082P00LogY ^ 2) = N3.frac (2351068000310284539025) (1317902715803888837743761) := hBridge9.trans hBridge8
  have hInt11 : (3016708949893174354619718569002532241824431187102410981427677088186719117941258658001193475864641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1317902715803888837743761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3975728917854112093462525566079320472244520811348077543367217538570971780468788605251336009858165995058754483715078254801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (30553485554157800126934466106215725067356757410123779160604195282091887275137437890625 : Int) * (2351068000310284539025 : Int) * (3975728917854112093462525566079320472244520811348077543367217538570971780468788605251336009858165995058754483715078254801 : Int) = (71833322184322945009610411043902339604811949870435821771782393878516183405767786907494220759412146494140625 : Int) * 3016708949893174354619718569002532241824431187102410981427677088186719117941258658001193475864641 * 1317902715803888837743761 := rfl
  have hBridge15 : (q11EdgeS003G037082P00LogP4 * (q11EdgeS003G037082P00LogY ^ 2)) = N3.frac (71833322184322945009610411043902339604811949870435821771782393878516183405767786907494220759412146494140625) (3975728917854112093462525566079320472244520811348077543367217538570971780468788605251336009858165995058754483715078254801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3975728917854112093462525566079320472244520811348077543367217538570971780468788605251336009858165995058754483715078254801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3975728917854112093462525566079320472244520811348077543367217538570971780468788605251336009858165995058754483715078254801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (71833322184322945009610411043902339604811949870435821771782393878516183405767786907494220759412146494140625 : Int) * 3975728917854112093462525566079320472244520811348077543367217538570971780468788605251336009858165995058754483715078254801 = (71833322184322945009610411043902339604811949870435821771782393878516183405767786907494220759412146494140625 : Int) * 3975728917854112093462525566079320472244520811348077543367217538570971780468788605251336009858165995058754483715078254801 := rfl
  have hBridge19 : (q11EdgeS003G037082P00LogP4 * (q11EdgeS003G037082P00LogY ^ 2)) = q11EdgeS003G037082P00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G037082P00LogY ^ 2) 4 q11EdgeS003G037082P00LogP4 q11EdgeS003G037082P00LogP5 q11EdgeS003G037082P00LogP4_exact hBridge19
theorem q11EdgeS003G037082P00LogP6_exact : (q11EdgeS003G037082P00LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G037082P00LogP6 := by
  have hBridge1 : q11EdgeS003G037082P00LogP6 = N3.frac (168885025143540546938451680946202776355604027839383883158700476645479845124638035048089634899175871039871994242420193691650390625) (5239623938139990400846599016446165600870189182885294292848145737770648002408366705887757313856939009300049637355374205672843675893375874306046561) := rfl
  have hBridge2 : q11EdgeS003G037082P00LogP5 = N3.frac (71833322184322945009610411043902339604811949870435821771782393878516183405767786907494220759412146494140625) (3975728917854112093462525566079320472244520811348077543367217538570971780468788605251336009858165995058754483715078254801) := rfl
  have hBridge3 : q11EdgeS003G037082P00LogY = N3.frac (48487812905) (1147999440681) := rfl
  have hInt4 : (1147999440681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1147999440681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1317902715803888837743761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (48487812905 : Int) * (48487812905 : Int) * (1317902715803888837743761 : Int) = (2351068000310284539025 : Int) * 1147999440681 * 1147999440681 := rfl
  have hBridge8 : (q11EdgeS003G037082P00LogY * q11EdgeS003G037082P00LogY) = N3.frac (2351068000310284539025) (1317902715803888837743761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G037082P00LogY ^ 2) = (q11EdgeS003G037082P00LogY * q11EdgeS003G037082P00LogY) := pow_two q11EdgeS003G037082P00LogY
  have hBridge10 : (q11EdgeS003G037082P00LogY ^ 2) = N3.frac (2351068000310284539025) (1317902715803888837743761) := hBridge9.trans hBridge8
  have hInt11 : (3975728917854112093462525566079320472244520811348077543367217538570971780468788605251336009858165995058754483715078254801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1317902715803888837743761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5239623938139990400846599016446165600870189182885294292848145737770648002408366705887757313856939009300049637355374205672843675893375874306046561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (71833322184322945009610411043902339604811949870435821771782393878516183405767786907494220759412146494140625 : Int) * (2351068000310284539025 : Int) * (5239623938139990400846599016446165600870189182885294292848145737770648002408366705887757313856939009300049637355374205672843675893375874306046561 : Int) = (168885025143540546938451680946202776355604027839383883158700476645479845124638035048089634899175871039871994242420193691650390625 : Int) * 3975728917854112093462525566079320472244520811348077543367217538570971780468788605251336009858165995058754483715078254801 * 1317902715803888837743761 := rfl
  have hBridge15 : (q11EdgeS003G037082P00LogP5 * (q11EdgeS003G037082P00LogY ^ 2)) = N3.frac (168885025143540546938451680946202776355604027839383883158700476645479845124638035048089634899175871039871994242420193691650390625) (5239623938139990400846599016446165600870189182885294292848145737770648002408366705887757313856939009300049637355374205672843675893375874306046561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5239623938139990400846599016446165600870189182885294292848145737770648002408366705887757313856939009300049637355374205672843675893375874306046561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5239623938139990400846599016446165600870189182885294292848145737770648002408366705887757313856939009300049637355374205672843675893375874306046561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (168885025143540546938451680946202776355604027839383883158700476645479845124638035048089634899175871039871994242420193691650390625 : Int) * 5239623938139990400846599016446165600870189182885294292848145737770648002408366705887757313856939009300049637355374205672843675893375874306046561 = (168885025143540546938451680946202776355604027839383883158700476645479845124638035048089634899175871039871994242420193691650390625 : Int) * 5239623938139990400846599016446165600870189182885294292848145737770648002408366705887757313856939009300049637355374205672843675893375874306046561 := rfl
  have hBridge19 : (q11EdgeS003G037082P00LogP5 * (q11EdgeS003G037082P00LogY ^ 2)) = q11EdgeS003G037082P00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G037082P00LogY ^ 2) 5 q11EdgeS003G037082P00LogP5 q11EdgeS003G037082P00LogP6 q11EdgeS003G037082P00LogP5_exact hBridge19
def q11EdgeS003G037082P00LogPositive : QI := ⟨((808590873047 : Rat) / 549755813888), ((101073859131 : Rat) / 68719476736)⟩
theorem q11EdgeS003G037082P00LogPositive_exact : logPos q11EdgeS003G037082P00LogArgument q11EdgeS003G037082P00LogK = q11EdgeS003G037082P00LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G037082P00LogArgument q11EdgeS003G037082P00LogK q11EdgeS003G037082P00LogDown q11EdgeS003G037082P00LogUp q11EdgeS003G037082P00LogY q11EdgeS003G037082P00LogH0 q11EdgeS003G037082P00LogP6 q11EdgeS003G037082P00LogPositive
    q11EdgeS003G037082P00LogDown_exact q11EdgeS003G037082P00LogUp_exact q11EdgeS003G037082P00LogY_exact q11EdgeS003G037082P00LogH0_exact q11EdgeS003G037082P00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G037082P00LogDown = N3.frac (598243626793) (549755813888) := rfl
  have hBridge5 : q11EdgeS003G037082P00LogUp = N3.frac (1196487253587) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G037082P00LogY = N3.frac (48487812905) (1147999440681) := rfl
  have hBridge7 : q11EdgeS003G037082P00LogH0 = N3.frac (43759051756563816837968625968989370454806974700027610966498831077240424179658671909026752630419587991151379252258906583236) (43733018096395233028087781226872525194689728924828852977039392924280689585156674657764696108439825945646299320865860802811) := rfl
  have hBridge8 : q11EdgeS003G037082P00LogP6 = N3.frac (168885025143540546938451680946202776355604027839383883158700476645479845124638035048089634899175871039871994242420193691650390625) (5239623938139990400846599016446165600870189182885294292848145737770648002408366705887757313856939009300049637355374205672843675893375874306046561) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (598243626793 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 598243626792 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G037082P00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (1147999440681 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1147999440680 rfl
  have hInt15 : (0 : Int) * 1147999440681 ≤ (48487812905 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 48487812905 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS003G037082P00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (1147999440681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (43733018096395233028087781226872525194689728924828852977039392924280689585156674657764696108439825945646299320865860802811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (50205480313953778858559430811419950890389889437039030711292004812378020628008844426867758226196857509146943527411518354254629632554291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (48487812905 : Int) * (43759051756563816837968625968989370454806974700027610966498831077240424179658671909026752630419587991151379252258906583236 : Int) * (50205480313953778858559430811419950890389889437039030711292004812378020628008844426867758226196857509146943527411518354254629632554291 : Int) = (2121780714472477956532111436244280926546415347144007298877721544174433291326127790285668362183501594162132872716228661027819977460580 : Int) * 1147999440681 * 43733018096395233028087781226872525194689728924828852977039392924280689585156674657764696108439825945646299320865860802811 := rfl
  have hBridge21 : (q11EdgeS003G037082P00LogY * q11EdgeS003G037082P00LogH0) = N3.frac (2121780714472477956532111436244280926546415347144007298877721544174433291326127790285668362183501594162132872716228661027819977460580) (50205480313953778858559430811419950890389889437039030711292004812378020628008844426867758226196857509146943527411518354254629632554291) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (50205480313953778858559430811419950890389889437039030711292004812378020628008844426867758226196857509146943527411518354254629632554291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (50205480313953778858559430811419950890389889437039030711292004812378020628008844426867758226196857509146943527411518354254629632554291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (2121780714472477956532111436244280926546415347144007298877721544174433291326127790285668362183501594162132872716228661027819977460580 : Int) * (50205480313953778858559430811419950890389889437039030711292004812378020628008844426867758226196857509146943527411518354254629632554291 : Int) = (4243561428944955913064222872488561853092830694288014597755443088348866582652255580571336724367003188324265745432457322055639954921160 : Int) * 1 * 50205480313953778858559430811419950890389889437039030711292004812378020628008844426867758226196857509146943527411518354254629632554291 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS003G037082P00LogY * q11EdgeS003G037082P00LogH0)) = N3.frac (4243561428944955913064222872488561853092830694288014597755443088348866582652255580571336724367003188324265745432457322055639954921160) (50205480313953778858559430811419950890389889437039030711292004812378020628008844426867758226196857509146943527411518354254629632554291) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (1147999440681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (5239623938139990400846599016446165600870189182885294292848145737770648002408366705887757313856939009300049637355374205672843675893375874306046561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (6015085350363487523650604659761282830146079468838974265969752725428678002623734919313887825873232953527187240989506472141879197196343546696240811044343548041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (48487812905 : Int) * (168885025143540546938451680946202776355604027839383883158700476645479845124638035048089634899175871039871994242420193691650390625 : Int) * (6015085350363487523650604659761282830146079468838974265969752725428678002623734919313887825873232953527187240989506472141879197196343546696240811044343548041 : Int) = (8188865501616214809233015656102233590122085850140457117071449134520348744351825449258602894660998173671721051975707566114605401295166015625 : Int) * 1147999440681 * 5239623938139990400846599016446165600870189182885294292848145737770648002408366705887757313856939009300049637355374205672843675893375874306046561 := rfl
  have hBridge31 : (q11EdgeS003G037082P00LogY * q11EdgeS003G037082P00LogP6) = N3.frac (8188865501616214809233015656102233590122085850140457117071449134520348744351825449258602894660998173671721051975707566114605401295166015625) (6015085350363487523650604659761282830146079468838974265969752725428678002623734919313887825873232953527187240989506472141879197196343546696240811044343548041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (1147999440681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1147999440681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1317902715803888837743761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (48487812905 : Int) * (48487812905 : Int) * (1317902715803888837743761 : Int) = (2351068000310284539025 : Int) * 1147999440681 * 1147999440681 := rfl
  have hBridge36 : (q11EdgeS003G037082P00LogY * q11EdgeS003G037082P00LogY) = N3.frac (2351068000310284539025) (1317902715803888837743761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS003G037082P00LogY ^ 2) = (q11EdgeS003G037082P00LogY * q11EdgeS003G037082P00LogY) := pow_two q11EdgeS003G037082P00LogY
  have hBridge38 : (q11EdgeS003G037082P00LogY ^ 2) = N3.frac (2351068000310284539025) (1317902715803888837743761) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1317902715803888837743761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1317902715803888837743761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 1317902715803888837743761 - (2351068000310284539025 : Int) * 1) * (1317902715803888837743761 : Int) = (1315551647803578553204736 : Int) * 1 * 1317902715803888837743761 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS003G037082P00LogY ^ 2)) = N3.frac (1315551647803578553204736) (1317902715803888837743761) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (6015085350363487523650604659761282830146079468838974265969752725428678002623734919313887825873232953527187240989506472141879197196343546696240811044343548041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1317902715803888837743761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (6004354759617456190262497435722443886076547196316549425514950157830913091189441438078106844791963699338444901913485234621198168650436694311168337106505302016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1315551647803578553204736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (8188865501616214809233015656102233590122085850140457117071449134520348744351825449258602894660998173671721051975707566114605401295166015625 : Int) * 1317902715803888837743761 * (6004354759617456190262497435722443886076547196316549425514950157830913091189441438078106844791963699338444901913485234621198168650436694311168337106505302016 : Int) = (8188865501616214809233015656102233590122085850140457117071449134520348744351825449258602894660998173671721051975707566114605401295166015625 : Int) * 6015085350363487523650604659761282830146079468838974265969752725428678002623734919313887825873232953527187240989506472141879197196343546696240811044343548041 * (1315551647803578553204736 : Int) := rfl
  have hBridge49 : ((q11EdgeS003G037082P00LogY * q11EdgeS003G037082P00LogP6) / ((1 : Rat) - (q11EdgeS003G037082P00LogY ^ 2))) = N3.frac (8188865501616214809233015656102233590122085850140457117071449134520348744351825449258602894660998173671721051975707566114605401295166015625) (6004354759617456190262497435722443886076547196316549425514950157830913091189441438078106844791963699338444901913485234621198168650436694311168337106505302016) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (6004354759617456190262497435722443886076547196316549425514950157830913091189441438078106844791963699338444901913485234621198168650436694311168337106505302016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (3002177379808728095131248717861221943038273598158274712757475078915456545594720719039053422395981849669222450956742617310599084325218347155584168553252651008 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (8188865501616214809233015656102233590122085850140457117071449134520348744351825449258602894660998173671721051975707566114605401295166015625 : Int) * (3002177379808728095131248717861221943038273598158274712757475078915456545594720719039053422395981849669222450956742617310599084325218347155584168553252651008 : Int) = (8188865501616214809233015656102233590122085850140457117071449134520348744351825449258602894660998173671721051975707566114605401295166015625 : Int) * 1 * 6004354759617456190262497435722443886076547196316549425514950157830913091189441438078106844791963699338444901913485234621198168650436694311168337106505302016 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS003G037082P00LogY * q11EdgeS003G037082P00LogP6) / ((1 : Rat) - (q11EdgeS003G037082P00LogY ^ 2)))) = N3.frac (8188865501616214809233015656102233590122085850140457117071449134520348744351825449258602894660998173671721051975707566114605401295166015625) (3002177379808728095131248717861221943038273598158274712757475078915456545594720719039053422395981849669222450956742617310599084325218347155584168553252651008) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS003G037082P00LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS003G037082P00LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS003G037082P00LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS003G037082P00LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1196487253587 : Int) * 549755813888 - (598243626793 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge70 : (q11EdgeS003G037082P00LogUp - q11EdgeS003G037082P00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1196487253586 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (598243626793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 549755813888 * (1196487253586 : Int) = (1 : Int) * 1099511627776 * (598243626793 : Int) := rfl
  have hBridge76 : ((q11EdgeS003G037082P00LogUp - q11EdgeS003G037082P00LogDown) / q11EdgeS003G037082P00LogDown) = N3.frac (1) (1196487253586) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (50205480313953778858559430811419950890389889437039030711292004812378020628008844426867758226196857509146943527411518354254629632554291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (3002177379808728095131248717861221943038273598158274712757475078915456545594720719039053422395981849669222450956742617310599084325218347155584168553252651008 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (11007983725965336348814578632157813791140336526580340613444075289356674000513975969809862548785266782120482320174722930138863309192467272903808618028593053696 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((4243561428944955913064222872488561853092830694288014597755443088348866582652255580571336724367003188324265745432457322055639954921160 : Int) * 3002177379808728095131248717861221943038273598158274712757475078915456545594720719039053422395981849669222450956742617310599084325218347155584168553252651008 - (8188865501616214809233015656102233590122085850140457117071449134520348744351825449258602894660998173671721051975707566114605401295166015625 : Int) * 50205480313953778858559430811419950890389889437039030711292004812378020628008844426867758226196857509146943527411518354254629632554291) * (11007983725965336348814578632157813791140336526580340613444075289356674000513975969809862548785266782120482320174722930138863309192467272903808618028593053696 : Int) = (930437371734040832854332660517681539522046634415794296216014812622501388219141210275306473880003011658570791257899143962746785103092843563685942533094378335 : Int) * 50205480313953778858559430811419950890389889437039030711292004812378020628008844426867758226196857509146943527411518354254629632554291 * 3002177379808728095131248717861221943038273598158274712757475078915456545594720719039053422395981849669222450956742617310599084325218347155584168553252651008 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS003G037082P00LogY * q11EdgeS003G037082P00LogH0)) - ((2 : Rat) * ((q11EdgeS003G037082P00LogY * q11EdgeS003G037082P00LogP6) / ((1 : Rat) - (q11EdgeS003G037082P00LogY ^ 2))))) = N3.frac (930437371734040832854332660517681539522046634415794296216014812622501388219141210275306473880003011658570791257899143962746785103092843563685942533094378335) (11007983725965336348814578632157813791140336526580340613444075289356674000513975969809862548785266782120482320174722930138863309192467272903808618028593053696) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS003G037082P00LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (11007983725965336348814578632157813791140336526580340613444075289356674000513975969809862548785266782120482320174722930138863309192467272903808618028593053696 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (5249015677435558485419549289778620620317619574823541933748281140020691871888149247078830027001031294880143318259583916730338720890267979099182423605248000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((930437371734040832854332660517681539522046634415794296216014812622501388219141210275306473880003011658570791257899143962746785103092843563685942533094378335 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 11007983725965336348814578632157813791140336526580340613444075289356674000513975969809862548785266782120482320174722930138863309192467272903808618028593053696) * (5249015677435558485419549289778620620317619574823541933748281140020691871888149247078830027001031294880143318259583916730338720890267979099182423605248000000000000000000000 : Int) = (7720347947282462060787628794556372630499973520767594182397627020397861118001383046427652445093353020612314798262845301086403652517913703613141015667469902424090079579337707 : Int) * 11007983725965336348814578632157813791140336526580340613444075289356674000513975969809862548785266782120482320174722930138863309192467272903808618028593053696 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS003G037082P00LogY * q11EdgeS003G037082P00LogH0)) - ((2 : Rat) * ((q11EdgeS003G037082P00LogY * q11EdgeS003G037082P00LogP6) / ((1 : Rat) - (q11EdgeS003G037082P00LogY ^ 2))))) + ((q11EdgeS003G037082P00LogK : Rat) * L2.lo)) = N3.frac (7720347947282462060787628794556372630499973520767594182397627020397861118001383046427652445093353020612314798262845301086403652517913703613141015667469902424090079579337707) (5249015677435558485419549289778620620317619574823541933748281140020691871888149247078830027001031294880143318259583916730338720890267979099182423605248000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (50205480313953778858559430811419950890389889437039030711292004812378020628008844426867758226196857509146943527411518354254629632554291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (3002177379808728095131248717861221943038273598158274712757475078915456545594720719039053422395981849669222450956742617310599084325218347155584168553252651008 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (33023951177896009046443735896473441373421009579741021840332225868070022001541927909429587646355800346361446960524168790416589927577401818711425854085779161088 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((4243561428944955913064222872488561853092830694288014597755443088348866582652255580571336724367003188324265745432457322055639954921160 : Int) * 3002177379808728095131248717861221943038273598158274712757475078915456545594720719039053422395981849669222450956742617310599084325218347155584168553252651008 + (8188865501616214809233015656102233590122085850140457117071449134520348744351825449258602894660998173671721051975707566114605401295166015625 : Int) * 50205480313953778858559430811419950890389889437039030711292004812378020628008844426867758226196857509146943527411518354254629632554291) * (33023951177896009046443735896473441373421009579741021840332225868070022001541927909429587646355800346361446960524168790416589927577401818711425854085779161088 : Int) = (2791312115202122678718039017109770421692484337496521871333933140957560740229304590273591797380168918664976056315657252666103498774844985212376656092935478755 : Int) * 50205480313953778858559430811419950890389889437039030711292004812378020628008844426867758226196857509146943527411518354254629632554291 * 3002177379808728095131248717861221943038273598158274712757475078915456545594720719039053422395981849669222450956742617310599084325218347155584168553252651008 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS003G037082P00LogY * q11EdgeS003G037082P00LogH0)) + ((2 : Rat) * ((q11EdgeS003G037082P00LogY * q11EdgeS003G037082P00LogP6) / ((1 : Rat) - (q11EdgeS003G037082P00LogY ^ 2))))) = N3.frac (2791312115202122678718039017109770421692484337496521871333933140957560740229304590273591797380168918664976056315657252666103498774844985212376656092935478755) (33023951177896009046443735896473441373421009579741021840332225868070022001541927909429587646355800346361446960524168790416589927577401818711425854085779161088) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (33023951177896009046443735896473441373421009579741021840332225868070022001541927909429587646355800346361446960524168790416589927577401818711425854085779161088 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1196487253586 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (33023951177896009046443735896473441373421009579741021840332225868070022001541927909429587646355800346361446960524168790416589927577401818711425854085779161088 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((2791312115202122678718039017109770421692484337496521871333933140957560740229304590273591797380168918664976056315657252666103498774844985212376656092935478755 : Int) * 1196487253586 + (1 : Int) * 33023951177896009046443735896473441373421009579741021840332225868070022001541927909429587646355800346361446960524168790416589927577401818711425854085779161088) * (33023951177896009046443735896473441373421009579741021840332225868070022001541927909429587646355800346361446960524168790416589927577401818711425854085779161088 : Int) = (2791312115229723433409674638569370929213434536843229155279038867419069703886960681740665252536923975983164916918506295009603191685594089433613542721987272163 : Int) * 33023951177896009046443735896473441373421009579741021840332225868070022001541927909429587646355800346361446960524168790416589927577401818711425854085779161088 * 1196487253586 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS003G037082P00LogY * q11EdgeS003G037082P00LogH0)) + ((2 : Rat) * ((q11EdgeS003G037082P00LogY * q11EdgeS003G037082P00LogP6) / ((1 : Rat) - (q11EdgeS003G037082P00LogY ^ 2))))) + ((q11EdgeS003G037082P00LogUp - q11EdgeS003G037082P00LogDown) / q11EdgeS003G037082P00LogDown)) = N3.frac (2791312115229723433409674638569370929213434536843229155279038867419069703886960681740665252536923975983164916918506295009603191685594089433613542721987272163) (33023951177896009046443735896473441373421009579741021840332225868070022001541927909429587646355800346361446960524168790416589927577401818711425854085779161088) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS003G037082P00LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (33023951177896009046443735896473441373421009579741021840332225868070022001541927909429587646355800346361446960524168790416589927577401818711425854085779161088 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (15747047032306675456258647869335861860952858724470625801244843420062075615664447741236490081003093884640429954778751750191016162670803937297547270815744000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((2791312115229723433409674638569370929213434536843229155279038867419069703886960681740665252536923975983164916918506295009603191685594089433613542721987272163 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 33023951177896009046443735896473441373421009579741021840332225868070022001541927909429587646355800346361446960524168790416589927577401818711425854085779161088) * (15747047032306675456258647869335861860952858724470625801244843420062075615664447741236490081003093884640429954778751750191016162670803937297547270815744000000000000000000000 : Int) = (23161043841860547333730419380501068235938560253364180647749176670053145075286250533292969902275679215658084549835723929598782781769326770020726498053100806818427528103863359 : Int) * 33023951177896009046443735896473441373421009579741021840332225868070022001541927909429587646355800346361446960524168790416589927577401818711425854085779161088 * 250000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS003G037082P00LogY * q11EdgeS003G037082P00LogH0)) + ((2 : Rat) * ((q11EdgeS003G037082P00LogY * q11EdgeS003G037082P00LogP6) / ((1 : Rat) - (q11EdgeS003G037082P00LogY ^ 2))))) + ((q11EdgeS003G037082P00LogUp - q11EdgeS003G037082P00LogDown) / q11EdgeS003G037082P00LogDown)) + ((q11EdgeS003G037082P00LogK : Rat) * L2.hi)) = N3.frac (23161043841860547333730419380501068235938560253364180647749176670053145075286250533292969902275679215658084549835723929598782781769326770020726498053100806818427528103863359) (15747047032306675456258647869335861860952858724470625801244843420062075615664447741236490081003093884640429954778751750191016162670803937297547270815744000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (5249015677435558485419549289778620620317619574823541933748281140020691871888149247078830027001031294880143318259583916730338720890267979099182423605248000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1617181746094 : Int) * 5249015677435558485419549289778620620317619574823541933748281140020691871888149247078830027001031294880143318259583916730338720890267979099182423605248000000000000000000000 ≤ (7720347947282462060787628794556372630499973520767594182397627020397861118001383046427652445093353020612314798262845301086403652517913703613141015667469902424090079579337707 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3623348498724435939238677278999433657305794122728171387501648332449337139944149794814088178244750197313022490895829208381092647988961707000028323897859673930979559585349632 rfl
  have hInt114 : (7720347947282462060787628794556372630499973520767594182397627020397861118001383046427652445093353020612314798262845301086403652517913703613141015667469902424090079579337707 : Int) * 1099511627776 < ((1617181746094 : Int)+1) * 5249015677435558485419549289778620620317619574823541933748281140020691871888149247078830027001031294880143318259583916730338720890267979099182423605248000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1625667178711122546180872010779186963011825452095370546246632807571354731943999452264741848756281097567120827363754708349246072901306272099154099707388326069020440414650367 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS003G037082P00LogY * q11EdgeS003G037082P00LogH0)) - ((2 : Rat) * ((q11EdgeS003G037082P00LogY * q11EdgeS003G037082P00LogP6) / ((1 : Rat) - (q11EdgeS003G037082P00LogY ^ 2))))) + ((q11EdgeS003G037082P00LogK : Rat) * L2.lo))) = N3.frac (1617181746094) 1099511627776 := root129_rdn_cert (1617181746094 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (15747047032306675456258647869335861860952858724470625801244843420062075615664447741236490081003093884640429954778751750191016162670803937297547270815744000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1617181746096 : Int)-1) * 15747047032306675456258647869335861860952858724470625801244843420062075615664447741236490081003093884640429954778751750191016162670803937297547270815744000000000000000000000 < (23161043841860547333730419380501068235938560253364180647749176670053145075286250533292969902275679215658084549835723929598782781769326770020726498053100806818427528103863359 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9593837427389166145546558306195034781044106344721004383077816726109661225995655222776343644204474943469366450068115241096584256892998153854246052628491098166788648373059583 rfl
  have hInt118 : (23161043841860547333730419380501068235938560253364180647749176670053145075286250533292969902275679215658084549835723929598782781769326770020726498053100806818427528103863359 : Int) * 1099511627776 ≤ (1617181746096 : Int) * 15747047032306675456258647869335861860952858724470625801244843420062075615664447741236490081003093884640429954778751750191016162670803937297547270815744000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6153209604917509310712089563140827079908752379749621418167026693952414389668792518460146436798618941171063504710636509094431905777805783443301218187252901833211351626940416 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS003G037082P00LogY * q11EdgeS003G037082P00LogH0)) + ((2 : Rat) * ((q11EdgeS003G037082P00LogY * q11EdgeS003G037082P00LogP6) / ((1 : Rat) - (q11EdgeS003G037082P00LogY ^ 2))))) + ((q11EdgeS003G037082P00LogUp - q11EdgeS003G037082P00LogDown) / q11EdgeS003G037082P00LogDown)) + ((q11EdgeS003G037082P00LogK : Rat) * L2.hi))) = N3.frac (1617181746096) 1099511627776 := root129_rup_cert (1617181746096 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS003G037082P00LogPositive.lo = N3.frac (808590873047) (549755813888) := rfl
  have hBridge121 : q11EdgeS003G037082P00LogPositive.hi = N3.frac (101073859131) (68719476736) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1617181746094 : Int) * 549755813888 = (808590873047 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS003G037082P00LogY * q11EdgeS003G037082P00LogH0)) - ((2 : Rat) * ((q11EdgeS003G037082P00LogY * q11EdgeS003G037082P00LogP6) / ((1 : Rat) - (q11EdgeS003G037082P00LogY ^ 2))))) + ((q11EdgeS003G037082P00LogK : Rat) * L2.lo))) = q11EdgeS003G037082P00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1617181746096 : Int) * 68719476736 = (101073859131 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS003G037082P00LogY * q11EdgeS003G037082P00LogH0)) + ((2 : Rat) * ((q11EdgeS003G037082P00LogY * q11EdgeS003G037082P00LogP6) / ((1 : Rat) - (q11EdgeS003G037082P00LogY ^ 2))))) + ((q11EdgeS003G037082P00LogUp - q11EdgeS003G037082P00LogDown) / q11EdgeS003G037082P00LogDown)) + ((q11EdgeS003G037082P00LogK : Rat) * L2.hi))) = q11EdgeS003G037082P00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS003G037082P00LogValue : QI := ⟨((808590873047 : Rat) / 549755813888), ((101073859131 : Rat) / 68719476736)⟩
theorem q11EdgeS003G037082P00LogValue_exact : logI q11EdgeS003G037082P00LogArgument = q11EdgeS003G037082P00LogValue := by
  refine q11LogI082_exact q11EdgeS003G037082P00LogArgument q11EdgeS003G037082P00LogK q11EdgeS003G037082P00LogPositive q11EdgeS003G037082P00LogValue q11EdgeS003G037082P00LogK_exact q11EdgeS003G037082P00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G037082P00LogArgument = N3.frac (121089653575168289858390868187028802511404001) (27818825840013550286627689322685000025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (27818825840013550286627689322685000025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27818825840013550286627689322685000024999999 rfl
  have hInt7 : (0 : Int) * 27818825840013550286627689322685000025000000 < (121089653575168289858390868187028802511404001 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 121089653575168289858390868187028802511404000 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G037082P00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G037082P00LogPositive.lo = N3.frac (808590873047) (549755813888) := rfl
  have hBridge10 : q11EdgeS003G037082P00LogPositive.hi = N3.frac (101073859131) (68719476736) := rfl
  have hBridge11 : q11EdgeS003G037082P00LogValue.lo = N3.frac (808590873047) (549755813888) := rfl
  have hBridge12 : q11EdgeS003G037082P00LogValue.hi = N3.frac (101073859131) (68719476736) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (808590873047 : Int) * 549755813888 = (808590873047 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS003G037082P00LogPositive.lo = q11EdgeS003G037082P00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (101073859131 : Int) * 68719476736 = (101073859131 : Int) * 68719476736 := rfl
  have hBridge20 : q11EdgeS003G037082P00LogPositive.hi = q11EdgeS003G037082P00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G037082P00AtanMagnitude : Rat := ((10672202932707740420751 : Rat) / 2682114490150000000000)
def q11EdgeS003G037082P00AtanReduced : Rat := ((2682114490150000000000 : Rat) / 10672202932707740420751)
def q11EdgeS003G037082P00AtanRatio : Rat := ((56255027892259579249 : Rat) / 45370926220980961683004)
def q11EdgeS003G037082P00AtanDown : Rat := ((340818793 : Rat) / 274877906944)
def q11EdgeS003G037082P00AtanUp : Rat := ((1363275173 : Rat) / 1099511627776)
def q11EdgeS003G037082P00AtanIndex : Nat := 1
theorem q11EdgeS003G037082P00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G037082P00AtanArgument = q11EdgeS003G037082P00AtanMagnitude := by
  have hBridge1 : q11EdgeS003G037082P00AtanArgument = N3.frac (10672202932707740420751) (2682114490150000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (2682114490150000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2682114490149999999999 rfl
  have hInt5 : (0 : Int) * 2682114490150000000000 ≤ (10672202932707740420751 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10672202932707740420751 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G037082P00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G037082P00AtanMagnitude = N3.frac (10672202932707740420751) (2682114490150000000000) := rfl
  have hInt8 : (2682114490150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2682114490150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (10672202932707740420751 : Int) * 2682114490150000000000 = (10672202932707740420751 : Int) * 2682114490150000000000 := rfl
  have hBridge11 : q11EdgeS003G037082P00AtanArgument = q11EdgeS003G037082P00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G037082P00AtanReduced_exact : q11AtanPArg082 q11EdgeS003G037082P00AtanMagnitude = q11EdgeS003G037082P00AtanReduced := by
  have hBridge1 : q11EdgeS003G037082P00AtanMagnitude = N3.frac (10672202932707740420751) (2682114490150000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (2682114490150000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2682114490149999999999 rfl
  have hInt5 : (1 : Int) * 2682114490150000000000 < (10672202932707740420751 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7990088442557740420750 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G037082P00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2682114490150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (10672202932707740420751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (10672202932707740420751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 2682114490150000000000 * (10672202932707740420751 : Int) = (2682114490150000000000 : Int) * 1 * (10672202932707740420751 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G037082P00AtanMagnitude) = N3.frac (2682114490150000000000) (10672202932707740420751) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G037082P00AtanReduced = N3.frac (2682114490150000000000) (10672202932707740420751) := rfl
  have hInt14 : (10672202932707740420751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (10672202932707740420751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2682114490150000000000 : Int) * 10672202932707740420751 = (2682114490150000000000 : Int) * 10672202932707740420751 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G037082P00AtanMagnitude) = q11EdgeS003G037082P00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G037082P00AtanIndex_exact : atIdx q11EdgeS003G037082P00AtanReduced = q11EdgeS003G037082P00AtanIndex := by
  have hBridge1 : q11EdgeS003G037082P00AtanReduced = N3.frac (2682114490150000000000) (10672202932707740420751) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (10672202932707740420751 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10672202932707740420750 rfl
  have hInt12 : (1 : Int) * 10672202932707740420751 ≤ (2682114490150000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10784712988492259579249 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G037082P00AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (10672202932707740420751 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10672202932707740420750 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (2682114490150000000000 : Int) * 8 < (3 : Int) * 10672202932707740420751 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10559692876923221262252 rfl
  have hBridge25 : q11EdgeS003G037082P00AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS003G037082P00AtanIndex]
theorem q11EdgeS003G037082P00AtanRatio_exact : (q11EdgeS003G037082P00AtanReduced - (q11EdgeS003G037082P00AtanIndex : Rat) / 4) / (1 + q11EdgeS003G037082P00AtanReduced * ((q11EdgeS003G037082P00AtanIndex : Rat) / 4)) = q11EdgeS003G037082P00AtanRatio := by
  have hBridge1 : q11EdgeS003G037082P00AtanReduced = N3.frac (2682114490150000000000) (10672202932707740420751) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS003G037082P00AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS003G037082P00AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS003G037082P00AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G037082P00AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (10672202932707740420751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (42688811730830961683004 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((2682114490150000000000 : Int) * 4 - (1 : Int) * 10672202932707740420751) * (42688811730830961683004 : Int) = (56255027892259579249 : Int) * 10672202932707740420751 * 4 := rfl
  have hBridge16 : (q11EdgeS003G037082P00AtanReduced - ((q11EdgeS003G037082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (56255027892259579249) (42688811730830961683004) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (10672202932707740420751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (10672202932707740420751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2682114490150000000000 : Int) * (1 : Int) * (10672202932707740420751 : Int) = (670528622537500000000 : Int) * 10672202932707740420751 * 4 := rfl
  have hBridge22 : (q11EdgeS003G037082P00AtanReduced * ((q11EdgeS003G037082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (670528622537500000000) (10672202932707740420751) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (10672202932707740420751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10672202932707740420751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 10672202932707740420751 + (670528622537500000000 : Int) * 1) * (10672202932707740420751 : Int) = (11342731555245240420751 : Int) * 1 * 10672202932707740420751 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G037082P00AtanReduced * ((q11EdgeS003G037082P00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (11342731555245240420751) (10672202932707740420751) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (42688811730830961683004 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (10672202932707740420751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (45370926220980961683004 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11342731555245240420751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (56255027892259579249 : Int) * 10672202932707740420751 * (45370926220980961683004 : Int) = (56255027892259579249 : Int) * 42688811730830961683004 * (11342731555245240420751 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G037082P00AtanReduced - ((q11EdgeS003G037082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G037082P00AtanReduced * ((q11EdgeS003G037082P00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (56255027892259579249) (45370926220980961683004) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G037082P00AtanRatio = N3.frac (56255027892259579249) (45370926220980961683004) := rfl
  have hInt35 : (45370926220980961683004 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (45370926220980961683004 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (56255027892259579249 : Int) * 45370926220980961683004 = (56255027892259579249 : Int) * 45370926220980961683004 := rfl
  have hBridge38 : ((q11EdgeS003G037082P00AtanReduced - ((q11EdgeS003G037082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G037082P00AtanReduced * ((q11EdgeS003G037082P00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G037082P00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G037082P00AtanDown_exact : rdn q11EdgeS003G037082P00AtanRatio = q11EdgeS003G037082P00AtanDown := by
  have hBridge1 : q11EdgeS003G037082P00AtanRatio = N3.frac (56255027892259579249) (45370926220980961683004) := rfl
  have hInt2 : 0 < (45370926220980961683004 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (1363275172 : Int) * 45370926220980961683004 ≤ (56255027892259579249 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 40695481783674174043536 rfl
  have hInt4 : (56255027892259579249 : Int) * 1099511627776 < ((1363275172 : Int)+1) * 45370926220980961683004 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4675444437306787639467 rfl
  have hBridge5 : (rdn q11EdgeS003G037082P00AtanRatio) = N3.frac (1363275172) 1099511627776 := root129_rdn_cert (1363275172 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G037082P00AtanDown = N3.frac (340818793) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1363275172 : Int) * 274877906944 = (340818793 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G037082P00AtanRatio) = q11EdgeS003G037082P00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G037082P00AtanUp_exact : rup q11EdgeS003G037082P00AtanRatio = q11EdgeS003G037082P00AtanUp := by
  have hBridge1 : q11EdgeS003G037082P00AtanRatio = N3.frac (56255027892259579249) (45370926220980961683004) := rfl
  have hInt2 : 0 < (45370926220980961683004 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((1363275173 : Int)-1) * 45370926220980961683004 < (56255027892259579249 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40695481783674174043535 rfl
  have hInt4 : (56255027892259579249 : Int) * 1099511627776 ≤ (1363275173 : Int) * 45370926220980961683004 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4675444437306787639468 rfl
  have hBridge5 : (rup q11EdgeS003G037082P00AtanRatio) = N3.frac (1363275173) 1099511627776 := root129_rup_cert (1363275173 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G037082P00AtanUp = N3.frac (1363275173) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1363275173 : Int) * 1099511627776 = (1363275173 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G037082P00AtanRatio) = q11EdgeS003G037082P00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G037082P00AtanH0 : Rat := ((1218998942032904148409077445906720285953579435361931918448191849012380576913023087381808986376725611352275325967916739 : Rat) / (495 * 2 ^ 380))
def q11EdgeS003G037082P00AtanH1 : Rat := ((5377770017076232061590739478460218487299245757058079263984651128793247975539316058436667772269 : Rat) / (495 * 2 ^ 304))
def q11EdgeS003G037082P00AtanH2 : Rat := ((42704508627223398285858358713726220598887665238818607491091923421415779 : Rat) / (495 * 2 ^ 228))
def q11EdgeS003G037082P00AtanH3 : Rat := ((565189410513536215921370500837453300943341847839 : Rat) / (693 * 2 ^ 152))
def q11EdgeS003G037082P00AtanH4 : Rat := ((831135455568010599818855 : Rat) / (99 * 2 ^ 76))
def q11EdgeS003G037082P00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G037082P00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G037082P00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G037082P00AtanP1 : Rat := ((116157449661976849 : Rat) / (1 * 2 ^ 76))
def q11EdgeS003G037082P00AtanP2 : Rat := ((13492553111974685592009750611968801 : Rat) / (1 * 2 ^ 152))
def q11EdgeS003G037082P00AtanP3 : Rat := ((1567260558915748624975053950176799079135577572288049 : Rat) / (1 * 2 ^ 228))
def q11EdgeS003G037082P00AtanP4 : Rat := ((182048989479457772555386086726978997560978263250864150125313397377601 : Rat) / (1 * 2 ^ 304))
def q11EdgeS003G037082P00AtanP5 : Rat := ((21146346331473869182501465549071799503226737098265902788408981191923339833358173159249 : Rat) / (1 * 2 ^ 380))
def q11EdgeS003G037082P00AtanP6 : Rat := ((2456305659532904766770867124212090650190889759834030348445039715954085651332647249921263152157028226401 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS003G037082P00AtanH6_exact : hsum (-q11EdgeS003G037082P00AtanDown ^ 2) 6 0 = q11EdgeS003G037082P00AtanH6 := by
  have hBridge1 : q11EdgeS003G037082P00AtanDown = N3.frac (340818793) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (340818793 : Int) * (340818793 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (116157449661976849 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G037082P00AtanDown * q11EdgeS003G037082P00AtanDown) = N3.frac (116157449661976849) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G037082P00AtanDown ^ 2) = (q11EdgeS003G037082P00AtanDown * q11EdgeS003G037082P00AtanDown) := pow_two q11EdgeS003G037082P00AtanDown
  have hBridge8 : (q11EdgeS003G037082P00AtanDown ^ 2) = N3.frac (116157449661976849) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G037082P00AtanDown ^ 2)) = N3.frac (-116157449661976849) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (116157449661976849) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G037082P00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G037082P00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G037082P00AtanH5_exact : hsum (-q11EdgeS003G037082P00AtanDown ^ 2) 5 1 = q11EdgeS003G037082P00AtanH5 := by
  have hBridge1 : q11EdgeS003G037082P00AtanDown = N3.frac (340818793) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (340818793 : Int) * (340818793 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (116157449661976849 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G037082P00AtanDown * q11EdgeS003G037082P00AtanDown) = N3.frac (116157449661976849) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G037082P00AtanDown ^ 2) = (q11EdgeS003G037082P00AtanDown * q11EdgeS003G037082P00AtanDown) := pow_two q11EdgeS003G037082P00AtanDown
  have hBridge8 : (q11EdgeS003G037082P00AtanDown ^ 2) = N3.frac (116157449661976849) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G037082P00AtanDown ^ 2)) = N3.frac (-116157449661976849) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (116157449661976849) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G037082P00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G037082P00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-116157449661976849 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G037082P00AtanDown ^ 2)) * q11EdgeS003G037082P00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G037082P00AtanDown ^ 2)) * q11EdgeS003G037082P00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G037082P00AtanDown ^ 2)) * q11EdgeS003G037082P00AtanH6)) = q11EdgeS003G037082P00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G037082P00AtanDown ^ 2) 5 0 q11EdgeS003G037082P00AtanH6 q11EdgeS003G037082P00AtanH5 q11EdgeS003G037082P00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_c452d7d6a6fb929b : q11EdgeS003G037082P00AtanH4 = N3.frac (831135455568010599818855) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS003G037082P00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G037082P00AtanH4_exact : hsum (-q11EdgeS003G037082P00AtanDown ^ 2) 4 2 = q11EdgeS003G037082P00AtanH4 := by
  have hBridge1 : q11EdgeS003G037082P00AtanDown = N3.frac (340818793) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (340818793 : Int) * (340818793 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (116157449661976849 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G037082P00AtanDown * q11EdgeS003G037082P00AtanDown) = N3.frac (116157449661976849) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G037082P00AtanDown ^ 2) = (q11EdgeS003G037082P00AtanDown * q11EdgeS003G037082P00AtanDown) := pow_two q11EdgeS003G037082P00AtanDown
  have hBridge8 : (q11EdgeS003G037082P00AtanDown ^ 2) = N3.frac (116157449661976849) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G037082P00AtanDown ^ 2)) = N3.frac (-116157449661976849) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (116157449661976849) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G037082P00AtanH4 = N3.frac (831135455568010599818855) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_c452d7d6a6fb929b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G037082P00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-116157449661976849 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-116157449661976849 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G037082P00AtanDown ^ 2)) * q11EdgeS003G037082P00AtanH5) = N3.frac (-116157449661976849) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-116157449661976849 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (831135455568010599818855 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G037082P00AtanDown ^ 2)) * q11EdgeS003G037082P00AtanH5)) = N3.frac (831135455568010599818855) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (831135455568010599818855 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (831135455568010599818855 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G037082P00AtanDown ^ 2)) * q11EdgeS003G037082P00AtanH5)) = q11EdgeS003G037082P00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G037082P00AtanDown ^ 2) 4 1 q11EdgeS003G037082P00AtanH5 q11EdgeS003G037082P00AtanH4 q11EdgeS003G037082P00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_300b11bddac863fa : q11EdgeS003G037082P00AtanH3 = N3.frac (565189410513536215921370500837453300943341847839) (((693 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS003G037082P00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G037082P00AtanH3_exact : hsum (-q11EdgeS003G037082P00AtanDown ^ 2) 3 3 = q11EdgeS003G037082P00AtanH3 := by
  have hBridge1 : q11EdgeS003G037082P00AtanDown = N3.frac (340818793) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (340818793 : Int) * (340818793 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (116157449661976849 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G037082P00AtanDown * q11EdgeS003G037082P00AtanDown) = N3.frac (116157449661976849) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G037082P00AtanDown ^ 2) = (q11EdgeS003G037082P00AtanDown * q11EdgeS003G037082P00AtanDown) := pow_two q11EdgeS003G037082P00AtanDown
  have hBridge8 : (q11EdgeS003G037082P00AtanDown ^ 2) = N3.frac (116157449661976849) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G037082P00AtanDown ^ 2)) = N3.frac (-116157449661976849) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (116157449661976849) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G037082P00AtanH3 = N3.frac (565189410513536215921370500837453300943341847839) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_300b11bddac863fa
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G037082P00AtanH4 = N3.frac (831135455568010599818855) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_c452d7d6a6fb929b
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-116157449661976849 : Int) * (831135455568010599818855 : Int) * (((99 * 2 ^ 152 : Nat) : Int) : Int) = (-96542574842425387249009220967580603687895 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G037082P00AtanDown ^ 2)) * q11EdgeS003G037082P00AtanH4) = N3.frac (-96542574842425387249009220967580603687895) (((99 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 152 : Nat) : Int) + (-96542574842425387249009220967580603687895 : Int) * 7) * (((693 * 2 ^ 152 : Nat) : Int) : Int) = (565189410513536215921370500837453300943341847839 : Int) * 7 * ((99 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G037082P00AtanDown ^ 2)) * q11EdgeS003G037082P00AtanH4)) = N3.frac (565189410513536215921370500837453300943341847839) (((693 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (565189410513536215921370500837453300943341847839 : Int) * ((693 * 2 ^ 152 : Nat) : Int) = (565189410513536215921370500837453300943341847839 : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G037082P00AtanDown ^ 2)) * q11EdgeS003G037082P00AtanH4)) = q11EdgeS003G037082P00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G037082P00AtanDown ^ 2) 3 2 q11EdgeS003G037082P00AtanH4 q11EdgeS003G037082P00AtanH3 q11EdgeS003G037082P00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_a5e8dc6c471ab9ab : q11EdgeS003G037082P00AtanH2 = N3.frac (42704508627223398285858358713726220598887665238818607491091923421415779) (((495 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS003G037082P00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G037082P00AtanH2_exact : hsum (-q11EdgeS003G037082P00AtanDown ^ 2) 2 4 = q11EdgeS003G037082P00AtanH2 := by
  have hBridge1 : q11EdgeS003G037082P00AtanDown = N3.frac (340818793) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (340818793 : Int) * (340818793 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (116157449661976849 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G037082P00AtanDown * q11EdgeS003G037082P00AtanDown) = N3.frac (116157449661976849) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G037082P00AtanDown ^ 2) = (q11EdgeS003G037082P00AtanDown * q11EdgeS003G037082P00AtanDown) := pow_two q11EdgeS003G037082P00AtanDown
  have hBridge8 : (q11EdgeS003G037082P00AtanDown ^ 2) = N3.frac (116157449661976849) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G037082P00AtanDown ^ 2)) = N3.frac (-116157449661976849) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (116157449661976849) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G037082P00AtanH2 = N3.frac (42704508627223398285858358713726220598887665238818607491091923421415779) (((495 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_a5e8dc6c471ab9ab
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G037082P00AtanH3 = N3.frac (565189410513536215921370500837453300943341847839) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_300b11bddac863fa
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((99 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-116157449661976849 : Int) * (565189410513536215921370500837453300943341847839 : Int) * (((99 * 2 ^ 228 : Nat) : Int) : Int) = (-9378708643029778838636822574877630714305297131863795239042668473 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G037082P00AtanDown ^ 2)) * q11EdgeS003G037082P00AtanH3) = N3.frac (-9378708643029778838636822574877630714305297131863795239042668473) (((99 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((495 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 228 : Nat) : Int) + (-9378708643029778838636822574877630714305297131863795239042668473 : Int) * 5) * (((495 * 2 ^ 228 : Nat) : Int) : Int) = (42704508627223398285858358713726220598887665238818607491091923421415779 : Int) * 5 * ((99 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G037082P00AtanDown ^ 2)) * q11EdgeS003G037082P00AtanH3)) = N3.frac (42704508627223398285858358713726220598887665238818607491091923421415779) (((495 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (42704508627223398285858358713726220598887665238818607491091923421415779 : Int) * ((495 * 2 ^ 228 : Nat) : Int) = (42704508627223398285858358713726220598887665238818607491091923421415779 : Int) * ((495 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G037082P00AtanDown ^ 2)) * q11EdgeS003G037082P00AtanH3)) = q11EdgeS003G037082P00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G037082P00AtanDown ^ 2) 2 3 q11EdgeS003G037082P00AtanH3 q11EdgeS003G037082P00AtanH2 q11EdgeS003G037082P00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_132e492d3f12e6c2 : q11EdgeS003G037082P00AtanH1 = N3.frac (5377770017076232061590739478460218487299245757058079263984651128793247975539316058436667772269) (((495 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS003G037082P00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G037082P00AtanH1_exact : hsum (-q11EdgeS003G037082P00AtanDown ^ 2) 1 5 = q11EdgeS003G037082P00AtanH1 := by
  have hBridge1 : q11EdgeS003G037082P00AtanDown = N3.frac (340818793) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (340818793 : Int) * (340818793 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (116157449661976849 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G037082P00AtanDown * q11EdgeS003G037082P00AtanDown) = N3.frac (116157449661976849) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G037082P00AtanDown ^ 2) = (q11EdgeS003G037082P00AtanDown * q11EdgeS003G037082P00AtanDown) := pow_two q11EdgeS003G037082P00AtanDown
  have hBridge8 : (q11EdgeS003G037082P00AtanDown ^ 2) = N3.frac (116157449661976849) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G037082P00AtanDown ^ 2)) = N3.frac (-116157449661976849) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (116157449661976849) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G037082P00AtanH1 = N3.frac (5377770017076232061590739478460218487299245757058079263984651128793247975539316058436667772269) (((495 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_132e492d3f12e6c2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G037082P00AtanH2 = N3.frac (42704508627223398285858358713726220598887665238818607491091923421415779) (((495 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_a5e8dc6c471ab9ab
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-116157449661976849 : Int) * (42704508627223398285858358713726220598887665238818607491091923421415779 : Int) * (((495 * 2 ^ 304 : Nat) : Int) : Int) = (-4960446811206157957138940539857876630802219992437694759657502318655835892845887501300371 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((495 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G037082P00AtanDown ^ 2)) * q11EdgeS003G037082P00AtanH2) = N3.frac (-4960446811206157957138940539857876630802219992437694759657502318655835892845887501300371) (((495 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 304 : Nat) : Int) + (-4960446811206157957138940539857876630802219992437694759657502318655835892845887501300371 : Int) * 3) * (((495 * 2 ^ 304 : Nat) : Int) : Int) = (5377770017076232061590739478460218487299245757058079263984651128793247975539316058436667772269 : Int) * 3 * ((495 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G037082P00AtanDown ^ 2)) * q11EdgeS003G037082P00AtanH2)) = N3.frac (5377770017076232061590739478460218487299245757058079263984651128793247975539316058436667772269) (((495 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (5377770017076232061590739478460218487299245757058079263984651128793247975539316058436667772269 : Int) * ((495 * 2 ^ 304 : Nat) : Int) = (5377770017076232061590739478460218487299245757058079263984651128793247975539316058436667772269 : Int) * ((495 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G037082P00AtanDown ^ 2)) * q11EdgeS003G037082P00AtanH2)) = q11EdgeS003G037082P00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G037082P00AtanDown ^ 2) 1 4 q11EdgeS003G037082P00AtanH2 q11EdgeS003G037082P00AtanH1 q11EdgeS003G037082P00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_793a6dd7d1d4e65f : q11EdgeS003G037082P00AtanH0 = N3.frac (1218998942032904148409077445906720285953579435361931918448191849012380576913023087381808986376725611352275325967916739) (((495 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS003G037082P00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G037082P00AtanH0_exact : hsum (-q11EdgeS003G037082P00AtanDown ^ 2) 0 6 = q11EdgeS003G037082P00AtanH0 := by
  have hBridge1 : q11EdgeS003G037082P00AtanDown = N3.frac (340818793) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (340818793 : Int) * (340818793 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (116157449661976849 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G037082P00AtanDown * q11EdgeS003G037082P00AtanDown) = N3.frac (116157449661976849) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G037082P00AtanDown ^ 2) = (q11EdgeS003G037082P00AtanDown * q11EdgeS003G037082P00AtanDown) := pow_two q11EdgeS003G037082P00AtanDown
  have hBridge8 : (q11EdgeS003G037082P00AtanDown ^ 2) = N3.frac (116157449661976849) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G037082P00AtanDown ^ 2)) = N3.frac (-116157449661976849) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (116157449661976849) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G037082P00AtanH0 = N3.frac (1218998942032904148409077445906720285953579435361931918448191849012380576913023087381808986376725611352275325967916739) (((495 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_793a6dd7d1d4e65f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G037082P00AtanH1 = N3.frac (5377770017076232061590739478460218487299245757058079263984651128793247975539316058436667772269) (((495 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_132e492d3f12e6c2
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-116157449661976849 : Int) * (5377770017076232061590739478460218487299245757058079263984651128793247975539316058436667772269 : Int) * (((495 * 2 ^ 380 : Nat) : Int) : Int) = (-624668050052220805357191472766141074998318092837841458478181471440392671865908819875883776466285179727482200381 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((495 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G037082P00AtanDown ^ 2)) * q11EdgeS003G037082P00AtanH1) = N3.frac (-624668050052220805357191472766141074998318092837841458478181471440392671865908819875883776466285179727482200381) (((495 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 380 : Nat) : Int) + (-624668050052220805357191472766141074998318092837841458478181471440392671865908819875883776466285179727482200381 : Int) * 1) * (((495 * 2 ^ 380 : Nat) : Int) : Int) = (1218998942032904148409077445906720285953579435361931918448191849012380576913023087381808986376725611352275325967916739 : Int) * 1 * ((495 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G037082P00AtanDown ^ 2)) * q11EdgeS003G037082P00AtanH1)) = N3.frac (1218998942032904148409077445906720285953579435361931918448191849012380576913023087381808986376725611352275325967916739) (((495 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (1218998942032904148409077445906720285953579435361931918448191849012380576913023087381808986376725611352275325967916739 : Int) * ((495 * 2 ^ 380 : Nat) : Int) = (1218998942032904148409077445906720285953579435361931918448191849012380576913023087381808986376725611352275325967916739 : Int) * ((495 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G037082P00AtanDown ^ 2)) * q11EdgeS003G037082P00AtanH1)) = q11EdgeS003G037082P00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G037082P00AtanDown ^ 2) 0 5 q11EdgeS003G037082P00AtanH1 q11EdgeS003G037082P00AtanH0 q11EdgeS003G037082P00AtanH1_exact hBridge33
theorem q11EdgeS003G037082P00AtanP0_exact : (q11EdgeS003G037082P00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G037082P00AtanP0 := by
  have hBridge1 : q11EdgeS003G037082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G037082P00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_9c91d5787128ae62 : q11EdgeS003G037082P00AtanP1 = N3.frac (116157449661976849) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS003G037082P00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G037082P00AtanP1_exact : (q11EdgeS003G037082P00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G037082P00AtanP1 := by
  have hBridge1 : q11EdgeS003G037082P00AtanP1 = N3.frac (116157449661976849) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_9c91d5787128ae62
  have hBridge2 : q11EdgeS003G037082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G037082P00AtanDown = N3.frac (340818793) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (340818793 : Int) * (340818793 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (116157449661976849 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G037082P00AtanDown * q11EdgeS003G037082P00AtanDown) = N3.frac (116157449661976849) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G037082P00AtanDown ^ 2) = (q11EdgeS003G037082P00AtanDown * q11EdgeS003G037082P00AtanDown) := pow_two q11EdgeS003G037082P00AtanDown
  have hBridge10 : (q11EdgeS003G037082P00AtanDown ^ 2) = N3.frac (116157449661976849) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (116157449661976849 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (116157449661976849 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G037082P00AtanP0 * (q11EdgeS003G037082P00AtanDown ^ 2)) = N3.frac (116157449661976849) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (116157449661976849 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (116157449661976849 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G037082P00AtanP0 * (q11EdgeS003G037082P00AtanDown ^ 2)) = q11EdgeS003G037082P00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G037082P00AtanDown ^ 2) 0 q11EdgeS003G037082P00AtanP0 q11EdgeS003G037082P00AtanP1 q11EdgeS003G037082P00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_c9a8805348eabf0d : q11EdgeS003G037082P00AtanP2 = N3.frac (13492553111974685592009750611968801) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS003G037082P00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G037082P00AtanP2_exact : (q11EdgeS003G037082P00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G037082P00AtanP2 := by
  have hBridge1 : q11EdgeS003G037082P00AtanP2 = N3.frac (13492553111974685592009750611968801) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_c9a8805348eabf0d
  have hBridge2 : q11EdgeS003G037082P00AtanP1 = N3.frac (116157449661976849) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_9c91d5787128ae62
  have hBridge3 : q11EdgeS003G037082P00AtanDown = N3.frac (340818793) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (340818793 : Int) * (340818793 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (116157449661976849 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G037082P00AtanDown * q11EdgeS003G037082P00AtanDown) = N3.frac (116157449661976849) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G037082P00AtanDown ^ 2) = (q11EdgeS003G037082P00AtanDown * q11EdgeS003G037082P00AtanDown) := pow_two q11EdgeS003G037082P00AtanDown
  have hBridge10 : (q11EdgeS003G037082P00AtanDown ^ 2) = N3.frac (116157449661976849) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (116157449661976849 : Int) * (116157449661976849 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (13492553111974685592009750611968801 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G037082P00AtanP1 * (q11EdgeS003G037082P00AtanDown ^ 2)) = N3.frac (13492553111974685592009750611968801) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (13492553111974685592009750611968801 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (13492553111974685592009750611968801 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G037082P00AtanP1 * (q11EdgeS003G037082P00AtanDown ^ 2)) = q11EdgeS003G037082P00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G037082P00AtanDown ^ 2) 1 q11EdgeS003G037082P00AtanP1 q11EdgeS003G037082P00AtanP2 q11EdgeS003G037082P00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_4f7ac3b87e9ed211 : q11EdgeS003G037082P00AtanP3 = N3.frac (1567260558915748624975053950176799079135577572288049) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS003G037082P00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G037082P00AtanP3_exact : (q11EdgeS003G037082P00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G037082P00AtanP3 := by
  have hBridge1 : q11EdgeS003G037082P00AtanP3 = N3.frac (1567260558915748624975053950176799079135577572288049) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_4f7ac3b87e9ed211
  have hBridge2 : q11EdgeS003G037082P00AtanP2 = N3.frac (13492553111974685592009750611968801) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_c9a8805348eabf0d
  have hBridge3 : q11EdgeS003G037082P00AtanDown = N3.frac (340818793) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (340818793 : Int) * (340818793 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (116157449661976849 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G037082P00AtanDown * q11EdgeS003G037082P00AtanDown) = N3.frac (116157449661976849) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G037082P00AtanDown ^ 2) = (q11EdgeS003G037082P00AtanDown * q11EdgeS003G037082P00AtanDown) := pow_two q11EdgeS003G037082P00AtanDown
  have hBridge10 : (q11EdgeS003G037082P00AtanDown ^ 2) = N3.frac (116157449661976849) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (13492553111974685592009750611968801 : Int) * (116157449661976849 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (1567260558915748624975053950176799079135577572288049 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G037082P00AtanP2 * (q11EdgeS003G037082P00AtanDown ^ 2)) = N3.frac (1567260558915748624975053950176799079135577572288049) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1567260558915748624975053950176799079135577572288049 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (1567260558915748624975053950176799079135577572288049 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G037082P00AtanP2 * (q11EdgeS003G037082P00AtanDown ^ 2)) = q11EdgeS003G037082P00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G037082P00AtanDown ^ 2) 2 q11EdgeS003G037082P00AtanP2 q11EdgeS003G037082P00AtanP3 q11EdgeS003G037082P00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_0acbc355002ccc77 : q11EdgeS003G037082P00AtanP4 = N3.frac (182048989479457772555386086726978997560978263250864150125313397377601) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS003G037082P00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G037082P00AtanP4_exact : (q11EdgeS003G037082P00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G037082P00AtanP4 := by
  have hBridge1 : q11EdgeS003G037082P00AtanP4 = N3.frac (182048989479457772555386086726978997560978263250864150125313397377601) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_0acbc355002ccc77
  have hBridge2 : q11EdgeS003G037082P00AtanP3 = N3.frac (1567260558915748624975053950176799079135577572288049) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_4f7ac3b87e9ed211
  have hBridge3 : q11EdgeS003G037082P00AtanDown = N3.frac (340818793) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (340818793 : Int) * (340818793 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (116157449661976849 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G037082P00AtanDown * q11EdgeS003G037082P00AtanDown) = N3.frac (116157449661976849) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G037082P00AtanDown ^ 2) = (q11EdgeS003G037082P00AtanDown * q11EdgeS003G037082P00AtanDown) := pow_two q11EdgeS003G037082P00AtanDown
  have hBridge10 : (q11EdgeS003G037082P00AtanDown ^ 2) = N3.frac (116157449661976849) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1567260558915748624975053950176799079135577572288049 : Int) * (116157449661976849 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (182048989479457772555386086726978997560978263250864150125313397377601 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G037082P00AtanP3 * (q11EdgeS003G037082P00AtanDown ^ 2)) = N3.frac (182048989479457772555386086726978997560978263250864150125313397377601) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (182048989479457772555386086726978997560978263250864150125313397377601 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (182048989479457772555386086726978997560978263250864150125313397377601 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G037082P00AtanP3 * (q11EdgeS003G037082P00AtanDown ^ 2)) = q11EdgeS003G037082P00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G037082P00AtanDown ^ 2) 3 q11EdgeS003G037082P00AtanP3 q11EdgeS003G037082P00AtanP4 q11EdgeS003G037082P00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_11d26fa068a08367 : q11EdgeS003G037082P00AtanP5 = N3.frac (21146346331473869182501465549071799503226737098265902788408981191923339833358173159249) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS003G037082P00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G037082P00AtanP5_exact : (q11EdgeS003G037082P00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G037082P00AtanP5 := by
  have hBridge1 : q11EdgeS003G037082P00AtanP5 = N3.frac (21146346331473869182501465549071799503226737098265902788408981191923339833358173159249) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_11d26fa068a08367
  have hBridge2 : q11EdgeS003G037082P00AtanP4 = N3.frac (182048989479457772555386086726978997560978263250864150125313397377601) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_0acbc355002ccc77
  have hBridge3 : q11EdgeS003G037082P00AtanDown = N3.frac (340818793) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (340818793 : Int) * (340818793 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (116157449661976849 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G037082P00AtanDown * q11EdgeS003G037082P00AtanDown) = N3.frac (116157449661976849) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G037082P00AtanDown ^ 2) = (q11EdgeS003G037082P00AtanDown * q11EdgeS003G037082P00AtanDown) := pow_two q11EdgeS003G037082P00AtanDown
  have hBridge10 : (q11EdgeS003G037082P00AtanDown ^ 2) = N3.frac (116157449661976849) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (182048989479457772555386086726978997560978263250864150125313397377601 : Int) * (116157449661976849 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (21146346331473869182501465549071799503226737098265902788408981191923339833358173159249 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G037082P00AtanP4 * (q11EdgeS003G037082P00AtanDown ^ 2)) = N3.frac (21146346331473869182501465549071799503226737098265902788408981191923339833358173159249) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (21146346331473869182501465549071799503226737098265902788408981191923339833358173159249 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (21146346331473869182501465549071799503226737098265902788408981191923339833358173159249 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G037082P00AtanP4 * (q11EdgeS003G037082P00AtanDown ^ 2)) = q11EdgeS003G037082P00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G037082P00AtanDown ^ 2) 4 q11EdgeS003G037082P00AtanP4 q11EdgeS003G037082P00AtanP5 q11EdgeS003G037082P00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_cd7deff1570f2647 : q11EdgeS003G037082P00AtanP6 = N3.frac (2456305659532904766770867124212090650190889759834030348445039715954085651332647249921263152157028226401) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS003G037082P00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G037082P00AtanP6_exact : (q11EdgeS003G037082P00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G037082P00AtanP6 := by
  have hBridge1 : q11EdgeS003G037082P00AtanP6 = N3.frac (2456305659532904766770867124212090650190889759834030348445039715954085651332647249921263152157028226401) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_cd7deff1570f2647
  have hBridge2 : q11EdgeS003G037082P00AtanP5 = N3.frac (21146346331473869182501465549071799503226737098265902788408981191923339833358173159249) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_11d26fa068a08367
  have hBridge3 : q11EdgeS003G037082P00AtanDown = N3.frac (340818793) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (340818793 : Int) * (340818793 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (116157449661976849 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G037082P00AtanDown * q11EdgeS003G037082P00AtanDown) = N3.frac (116157449661976849) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G037082P00AtanDown ^ 2) = (q11EdgeS003G037082P00AtanDown * q11EdgeS003G037082P00AtanDown) := pow_two q11EdgeS003G037082P00AtanDown
  have hBridge10 : (q11EdgeS003G037082P00AtanDown ^ 2) = N3.frac (116157449661976849) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (21146346331473869182501465549071799503226737098265902788408981191923339833358173159249 : Int) * (116157449661976849 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (2456305659532904766770867124212090650190889759834030348445039715954085651332647249921263152157028226401 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G037082P00AtanP5 * (q11EdgeS003G037082P00AtanDown ^ 2)) = N3.frac (2456305659532904766770867124212090650190889759834030348445039715954085651332647249921263152157028226401) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2456305659532904766770867124212090650190889759834030348445039715954085651332647249921263152157028226401 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (2456305659532904766770867124212090650190889759834030348445039715954085651332647249921263152157028226401 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G037082P00AtanP5 * (q11EdgeS003G037082P00AtanDown ^ 2)) = q11EdgeS003G037082P00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G037082P00AtanDown ^ 2) 5 q11EdgeS003G037082P00AtanP5 q11EdgeS003G037082P00AtanP6 q11EdgeS003G037082P00AtanP5_exact hBridge19
def q11EdgeS003G037082P00AtanSeries : QI := ⟨((408084298884670084034174695304327044982443771347437432006298077526673877239052515301242262789264003365332229410811887087165600447714942107507234458201 : Rat) / (6435 * 2 ^ 494)), ((408084299184011344248077437108160562851823137595503900922608653901975154160204824585131226177506309891537588206109884426295173195860201965266252838311 : Rat) / (6435 * 2 ^ 494))⟩
def q11EdgeS003G037082P00AtanShifted : QI := ⟨((7728358726421707857809867977800765118678901262341847805827235556302765247110997231403665247656968791454660262578805966143151420231204286174836748299534182823137026313 : Rat) / (613689422607421875 * 2 ^ 494)), ((7728358726450255265043312299848995127475816720243277123867356247394471888969222856712366845729878607271278509985189507864608967598721928471367357531829614032636174071 : Rat) / (613689422607421875 * 2 ^ 494))⟩
def q11EdgeS003G037082P00AtanPositive : QI := ⟨((41576120162530782492125544022629823887144608329359551919248068706374073402677457065392804893686344628128693234854131982853664670930144701910625042115182620006936387849 : Rat) / (613689422607421875 * 2 ^ 494)), ((41576120162559329899515929375313080536636372054243161121487347436903663555127703589413922641285076254613078433613746546718977580030211184975376024187292270872263483127 : Rat) / (613689422607421875 * 2 ^ 494))⟩
def q11EdgeS003G037082P00AtanValue : QI := ⟨((1456388663039 : Rat) / 1099511627776), ((1456388663041 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_b3016f7406399a56 : q11EdgeS003G037082P00AtanSeries.lo = N3.frac (408084298884670084034174695304327044982443771347437432006298077526673877239052515301242262789264003365332229410811887087165600447714942107507234458201) (((6435 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G037082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_89c1cb3c70cb2007 : q11EdgeS003G037082P00AtanSeries.hi = N3.frac (408084299184011344248077437108160562851823137595503900922608653901975154160204824585131226177506309891537588206109884426295173195860201965266252838311) (((6435 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G037082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G037082P00AtanSeries_exact : atser q11EdgeS003G037082P00AtanRatio = q11EdgeS003G037082P00AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G037082P00AtanRatio q11EdgeS003G037082P00AtanDown q11EdgeS003G037082P00AtanUp q11EdgeS003G037082P00AtanH0 q11EdgeS003G037082P00AtanP6 q11EdgeS003G037082P00AtanSeries
    q11EdgeS003G037082P00AtanDown_exact q11EdgeS003G037082P00AtanUp_exact q11EdgeS003G037082P00AtanH0_exact q11EdgeS003G037082P00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G037082P00AtanDown = N3.frac (340818793) (274877906944) := rfl
  have hBridge5 : q11EdgeS003G037082P00AtanUp = N3.frac (1363275173) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G037082P00AtanH0 = N3.frac (1218998942032904148409077445906720285953579435361931918448191849012380576913023087381808986376725611352275325967916739) (((495 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_793a6dd7d1d4e65f
  have hBridge7 : q11EdgeS003G037082P00AtanP6 = N3.frac (2456305659532904766770867124212090650190889759834030348445039715954085651332647249921263152157028226401) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_cd7deff1570f2647
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt10 : (0 : Int) * 274877906944 ≤ (340818793 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 340818793 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS003G037082P00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((495 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt14 : (((495 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt15 : (340818793 : Int) * (1218998942032904148409077445906720285953579435361931918448191849012380576913023087381808986376725611352275325967916739 : Int) * (((495 * 2 ^ 418 : Nat) : Int) : Int) = (415457748091931358145474645357451198447313797189675154593687179012837790280140194622601668893469066153269574400066939710476027 : Int) * 274877906944 * ((495 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G037082P00AtanDown * q11EdgeS003G037082P00AtanH0) = N3.frac (415457748091931358145474645357451198447313797189675154593687179012837790280140194622601668893469066153269574400066939710476027) (((495 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (340818793 : Int) * (2456305659532904766770867124212090650190889759834030348445039715954085651332647249921263152157028226401 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (837155130121073546394793440837345811404644267542694103682407862828534315105811677212934252553533706588919553993 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS003G037082P00AtanDown * q11EdgeS003G037082P00AtanP6) = N3.frac (837155130121073546394793440837345811404644267542694103682407862828534315105811677212934252553533706588919553993) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (837155130121073546394793440837345811404644267542694103682407862828534315105811677212934252553533706588919553993 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (837155130121073546394793440837345811404644267542694103682407862828534315105811677212934252553533706588919553993 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS003G037082P00AtanDown * q11EdgeS003G037082P00AtanP6) / (13 : Rat)) = N3.frac (837155130121073546394793440837345811404644267542694103682407862828534315105811677212934252553533706588919553993) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((495 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt30 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt32 : ((415457748091931358145474645357451198447313797189675154593687179012837790280140194622601668893469066153269574400066939710476027 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (837155130121073546394793440837345811404644267542694103682407862828534315105811677212934252553533706588919553993 : Int) * ((495 * 2 ^ 418 : Nat) : Int)) * (((6435 * 2 ^ 494 : Nat) : Int) : Int) = (408084298884670084034174695304327044982443771347437432006298077526673877239052515301242262789264003365332229410811887087165600447714942107507234458201 : Int) * ((495 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS003G037082P00AtanDown * q11EdgeS003G037082P00AtanH0) - ((q11EdgeS003G037082P00AtanDown * q11EdgeS003G037082P00AtanP6) / (13 : Rat))) = N3.frac (408084298884670084034174695304327044982443771347437432006298077526673877239052515301242262789264003365332229410811887087165600447714942107507234458201) (((6435 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((495 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt35 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt37 : ((415457748091931358145474645357451198447313797189675154593687179012837790280140194622601668893469066153269574400066939710476027 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (837155130121073546394793440837345811404644267542694103682407862828534315105811677212934252553533706588919553993 : Int) * ((495 * 2 ^ 418 : Nat) : Int)) * (((6435 * 2 ^ 494 : Nat) : Int) : Int) = (408084298884670084034174695304327045811227350167300242937143583955646230529650340168509425434847787565581201365565447527970510475713311630537592911271 : Int) * ((495 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS003G037082P00AtanDown * q11EdgeS003G037082P00AtanH0) + ((q11EdgeS003G037082P00AtanDown * q11EdgeS003G037082P00AtanP6) / (13 : Rat))) = N3.frac (408084298884670084034174695304327045811227350167300242937143583955646230529650340168509425434847787565581201365565447527970510475713311630537592911271) (((6435 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1363275173 : Int) * 274877906944 - (340818793 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge43 : (q11EdgeS003G037082P00AtanUp - q11EdgeS003G037082P00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt47 : ((408084298884670084034174695304327045811227350167300242937143583955646230529650340168509425434847787565581201365565447527970510475713311630537592911271 : Int) * 1099511627776 + (1 : Int) * ((6435 * 2 ^ 494 : Nat) : Int)) * (((6435 * 2 ^ 494 : Nat) : Int) : Int) = (408084299184011344248077437108160562851823137595503900922608653901975154160204824585131226177506309891537588206109884426295173195860201965266252838311 : Int) * ((6435 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS003G037082P00AtanDown * q11EdgeS003G037082P00AtanH0) + ((q11EdgeS003G037082P00AtanDown * q11EdgeS003G037082P00AtanP6) / (13 : Rat))) + (q11EdgeS003G037082P00AtanUp - q11EdgeS003G037082P00AtanDown)) = N3.frac (408084299184011344248077437108160562851823137595503900922608653901975154160204824585131226177506309891537588206109884426295173195860201965266252838311) (((6435 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS003G037082P00AtanSeries.lo = N3.frac (408084298884670084034174695304327044982443771347437432006298077526673877239052515301242262789264003365332229410811887087165600447714942107507234458201) (((6435 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_b3016f7406399a56
  have hBridge52 : q11EdgeS003G037082P00AtanSeries.hi = N3.frac (408084299184011344248077437108160562851823137595503900922608653901975154160204824585131226177506309891537588206109884426295173195860201965266252838311) (((6435 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_89c1cb3c70cb2007
  have hInt53 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt54 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt55 : (408084298884670084034174695304327044982443771347437432006298077526673877239052515301242262789264003365332229410811887087165600447714942107507234458201 : Int) * ((6435 * 2 ^ 494 : Nat) : Int) = (408084298884670084034174695304327044982443771347437432006298077526673877239052515301242262789264003365332229410811887087165600447714942107507234458201 : Int) * ((6435 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS003G037082P00AtanDown * q11EdgeS003G037082P00AtanH0) - ((q11EdgeS003G037082P00AtanDown * q11EdgeS003G037082P00AtanP6) / (13 : Rat))) = q11EdgeS003G037082P00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt58 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt59 : (408084299184011344248077437108160562851823137595503900922608653901975154160204824585131226177506309891537588206109884426295173195860201965266252838311 : Int) * ((6435 * 2 ^ 494 : Nat) : Int) = (408084299184011344248077437108160562851823137595503900922608653901975154160204824585131226177506309891537588206109884426295173195860201965266252838311 : Int) * ((6435 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS003G037082P00AtanDown * q11EdgeS003G037082P00AtanH0) + ((q11EdgeS003G037082P00AtanDown * q11EdgeS003G037082P00AtanP6) / (13 : Rat))) + (q11EdgeS003G037082P00AtanUp - q11EdgeS003G037082P00AtanDown)) = q11EdgeS003G037082P00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_14e13746e1fa74af : q11EdgeS003G037082P00AtanShifted.lo = N3.frac (7728358726421707857809867977800765118678901262341847805827235556302765247110997231403665247656968791454660262578805966143151420231204286174836748299534182823137026313) (((613689422607421875 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G037082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7fe9ccb05abe75a2 : q11EdgeS003G037082P00AtanShifted.hi = N3.frac (7728358726450255265043312299848995127475816720243277123867356247394471888969222856712366845729878607271278509985189507864608967598721928471367357531829614032636174071) (((613689422607421875 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G037082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G037082P00AtanShifted_exact : atanS q11EdgeS003G037082P00AtanReduced = q11EdgeS003G037082P00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G037082P00AtanReduced q11EdgeS003G037082P00AtanRatio q11EdgeS003G037082P00AtanIndex q11EdgeS003G037082P00AtanSeries q11EdgeS003G037082P00AtanShifted
    q11EdgeS003G037082P00AtanIndex_exact q11EdgeS003G037082P00AtanRatio_exact q11EdgeS003G037082P00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G037082P00AtanSeries.lo = N3.frac (408084298884670084034174695304327044982443771347437432006298077526673877239052515301242262789264003365332229410811887087165600447714942107507234458201) (((6435 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_b3016f7406399a56
  have hBridge9 : q11EdgeS003G037082P00AtanSeries.hi = N3.frac (408084299184011344248077437108160562851823137595503900922608653901975154160204824585131226177506309891537588206109884426295173195860201965266252838311) (((6435 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_89c1cb3c70cb2007
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt12 : (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt13 : ((244978663126864154172 : Int) * ((6435 * 2 ^ 494 : Nat) : Int) + (408084298884670084034174695304327044982443771347437432006298077526673877239052515301242262789264003365332229410811887087165600447714942107507234458201 : Int) * 1000000000000000000000) * (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) = (7728358726421707857809867977800765118678901262341847805827235556302765247110997231403665247656968791454660262578805966143151420231204286174836748299534182823137026313 : Int) * 1000000000000000000000 * ((6435 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS003G037082P00AtanSeries.lo) = N3.frac (7728358726421707857809867977800765118678901262341847805827235556302765247110997231403665247656968791454660262578805966143151420231204286174836748299534182823137026313) (((613689422607421875 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt17 : (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt18 : ((244978663126864154174 : Int) * ((6435 * 2 ^ 494 : Nat) : Int) + (408084299184011344248077437108160562851823137595503900922608653901975154160204824585131226177506309891537588206109884426295173195860201965266252838311 : Int) * 1000000000000000000000) * (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) = (7728358726450255265043312299848995127475816720243277123867356247394471888969222856712366845729878607271278509985189507864608967598721928471367357531829614032636174071 : Int) * 1000000000000000000000 * ((6435 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS003G037082P00AtanSeries.hi) = N3.frac (7728358726450255265043312299848995127475816720243277123867356247394471888969222856712366845729878607271278509985189507864608967598721928471367357531829614032636174071) (((613689422607421875 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G037082P00AtanShifted.lo = N3.frac (7728358726421707857809867977800765118678901262341847805827235556302765247110997231403665247656968791454660262578805966143151420231204286174836748299534182823137026313) (((613689422607421875 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_14e13746e1fa74af
  have hBridge21 : q11EdgeS003G037082P00AtanShifted.hi = N3.frac (7728358726450255265043312299848995127475816720243277123867356247394471888969222856712366845729878607271278509985189507864608967598721928471367357531829614032636174071) (((613689422607421875 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_7fe9ccb05abe75a2
  have hInt22 : (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt23 : (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt24 : (7728358726421707857809867977800765118678901262341847805827235556302765247110997231403665247656968791454660262578805966143151420231204286174836748299534182823137026313 : Int) * ((613689422607421875 * 2 ^ 494 : Nat) : Int) = (7728358726421707857809867977800765118678901262341847805827235556302765247110997231403665247656968791454660262578805966143151420231204286174836748299534182823137026313 : Int) * ((613689422607421875 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS003G037082P00AtanSeries.lo) = q11EdgeS003G037082P00AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt27 : (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt28 : (7728358726450255265043312299848995127475816720243277123867356247394471888969222856712366845729878607271278509985189507864608967598721928471367357531829614032636174071 : Int) * ((613689422607421875 * 2 ^ 494 : Nat) : Int) = (7728358726450255265043312299848995127475816720243277123867356247394471888969222856712366845729878607271278509985189507864608967598721928471367357531829614032636174071 : Int) * ((613689422607421875 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS003G037082P00AtanSeries.hi) = q11EdgeS003G037082P00AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G037082P00AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_b22f1ffe5a0438cf : q11EdgeS003G037082P00AtanPositive.lo = N3.frac (41576120162530782492125544022629823887144608329359551919248068706374073402677457065392804893686344628128693234854131982853664670930144701910625042115182620006936387849) (((613689422607421875 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G037082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7b41271eae0e025a : q11EdgeS003G037082P00AtanPositive.hi = N3.frac (41576120162559329899515929375313080536636372054243161121487347436903663555127703589413922641285076254613078433613746546718977580030211184975376024187292270872263483127) (((613689422607421875 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G037082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G037082P00AtanPositive_exact : atanP q11EdgeS003G037082P00AtanMagnitude = q11EdgeS003G037082P00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G037082P00AtanMagnitude q11EdgeS003G037082P00AtanReduced q11EdgeS003G037082P00AtanShifted q11EdgeS003G037082P00AtanPositive
    q11EdgeS003G037082P00AtanReduced_exact q11EdgeS003G037082P00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G037082P00AtanMagnitude = N3.frac (10672202932707740420751) (2682114490150000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (2682114490150000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2682114490149999999999 rfl
  have hInt7 : (1 : Int) * 2682114490150000000000 < (10672202932707740420751 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7990088442557740420750 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G037082P00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G037082P00AtanShifted.lo = N3.frac (7728358726421707857809867977800765118678901262341847805827235556302765247110997231403665247656968791454660262578805966143151420231204286174836748299534182823137026313) (((613689422607421875 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_14e13746e1fa74af
  have hBridge24 : q11EdgeS003G037082P00AtanShifted.hi = N3.frac (7728358726450255265043312299848995127475816720243277123867356247394471888969222856712366845729878607271278509985189507864608967598721928471367357531829614032636174071) (((613689422607421875 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_7fe9ccb05abe75a2
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt32 : (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt33 : ((157079632679489661923 : Int) * ((613689422607421875 * 2 ^ 494 : Nat) : Int) - (7728358726450255265043312299848995127475816720243277123867356247394471888969222856712366845729878607271278509985189507864608967598721928471367357531829614032636174071 : Int) * 100000000000000000000) * (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) = (41576120162530782492125544022629823887144608329359551919248068706374073402677457065392804893686344628128693234854131982853664670930144701910625042115182620006936387849 : Int) * 100000000000000000000 * ((613689422607421875 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G037082P00AtanShifted.hi) = N3.frac (41576120162530782492125544022629823887144608329359551919248068706374073402677457065392804893686344628128693234854131982853664670930144701910625042115182620006936387849) (((613689422607421875 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt42 : (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt43 : ((314159265358979323847 : Int) * ((613689422607421875 * 2 ^ 494 : Nat) : Int) - (7728358726421707857809867977800765118678901262341847805827235556302765247110997231403665247656968791454660262578805966143151420231204286174836748299534182823137026313 : Int) * 200000000000000000000) * (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) = (41576120162559329899515929375313080536636372054243161121487347436903663555127703589413922641285076254613078433613746546718977580030211184975376024187292270872263483127 : Int) * 200000000000000000000 * ((613689422607421875 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G037082P00AtanShifted.lo) = N3.frac (41576120162559329899515929375313080536636372054243161121487347436903663555127703589413922641285076254613078433613746546718977580030211184975376024187292270872263483127) (((613689422607421875 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G037082P00AtanPositive.lo = N3.frac (41576120162530782492125544022629823887144608329359551919248068706374073402677457065392804893686344628128693234854131982853664670930144701910625042115182620006936387849) (((613689422607421875 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_b22f1ffe5a0438cf
  have hBridge46 : q11EdgeS003G037082P00AtanPositive.hi = N3.frac (41576120162559329899515929375313080536636372054243161121487347436903663555127703589413922641285076254613078433613746546718977580030211184975376024187292270872263483127) (((613689422607421875 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_7b41271eae0e025a
  have hInt47 : (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt48 : (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt49 : (41576120162530782492125544022629823887144608329359551919248068706374073402677457065392804893686344628128693234854131982853664670930144701910625042115182620006936387849 : Int) * ((613689422607421875 * 2 ^ 494 : Nat) : Int) = (41576120162530782492125544022629823887144608329359551919248068706374073402677457065392804893686344628128693234854131982853664670930144701910625042115182620006936387849 : Int) * ((613689422607421875 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G037082P00AtanShifted.hi) = q11EdgeS003G037082P00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt52 : (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt53 : (41576120162559329899515929375313080536636372054243161121487347436903663555127703589413922641285076254613078433613746546718977580030211184975376024187292270872263483127 : Int) * ((613689422607421875 * 2 ^ 494 : Nat) : Int) = (41576120162559329899515929375313080536636372054243161121487347436903663555127703589413922641285076254613078433613746546718977580030211184975376024187292270872263483127 : Int) * ((613689422607421875 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G037082P00AtanShifted.lo) = q11EdgeS003G037082P00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G037082P00AtanValue_exact : atanI q11EdgeS003G037082P00AtanArgument = q11EdgeS003G037082P00AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G037082P00AtanArgument q11EdgeS003G037082P00AtanMagnitude q11EdgeS003G037082P00AtanPositive q11EdgeS003G037082P00AtanValue
    q11EdgeS003G037082P00AtanMagnitude_exact q11EdgeS003G037082P00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G037082P00AtanArgument = N3.frac (10672202932707740420751) (2682114490150000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (2682114490150000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2682114490149999999999 rfl
  have hInt7 : (0 : Int) * 2682114490150000000000 ≤ (10672202932707740420751 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10672202932707740420751 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G037082P00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G037082P00AtanPositive.lo = N3.frac (41576120162530782492125544022629823887144608329359551919248068706374073402677457065392804893686344628128693234854131982853664670930144701910625042115182620006936387849) (((613689422607421875 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_b22f1ffe5a0438cf
  have hBridge10 : q11EdgeS003G037082P00AtanPositive.hi = N3.frac (41576120162559329899515929375313080536636372054243161121487347436903663555127703589413922641285076254613078433613746546718977580030211184975376024187292270872263483127) (((613689422607421875 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_7b41271eae0e025a
  have hInt11 : 0 < ((613689422607421875 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 613689422607421875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt12 : (1456388663039 : Int) * ((613689422607421875 * 2 ^ 494 : Nat) : Int) ≤ (41576120162530782492125544022629823887144608329359551919248068706374073402677457065392804893686344628128693234854131982853664670930144701910625042115182620006936387849 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 12956260480459305442646885116252371634568646519006517905045522280809805435335366903235372659310134934519935147422068041438974446505794672801853951331092214739657293824 rfl
  have hInt13 : (41576120162530782492125544022629823887144608329359551919248068706374073402677457065392804893686344628128693234854131982853664670930144701910625042115182620006936387849 : Int) * 1099511627776 < ((1456388663039 : Int)+1) * ((613689422607421875 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 18431945646546022696322768280183605205262961368570184213358657461673424469828995230318017611336069494251137199087700112205100121457049258363735552668907785260342706175 rfl
  have hBridge14 : (rdn q11EdgeS003G037082P00AtanPositive.lo) = N3.frac (1456388663039) 1099511627776 := root129_rdn_cert (1456388663039 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((613689422607421875 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 613689422607421875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt16 : ((1456388663041 : Int)-1) * ((613689422607421875 * 2 ^ 494 : Nat) : Int) < (41576120162559329899515929375313080536636372054243161121487347436903663555127703589413922641285076254613078433613746546718977580030211184975376024187292270872263483127 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 12956260722041188724352599743281411046703228727391957035405877593037126009116064430926108297482332640533968046818806995994921942886840247836140080625933702531280535551 rfl
  have hInt17 : (41576120162559329899515929375313080536636372054243161121487347436903663555127703589413922641285076254613078433613746546718977580030211184975376024187292270872263483127 : Int) * 1099511627776 ≤ (1456388663041 : Int) * ((613689422607421875 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 18431945404964139414617053653154565793128379160184745082998302149446103896048297702627281973163871788237104299690961157649152625076003683329449423374066297468719464448 rfl
  have hBridge18 : (rup q11EdgeS003G037082P00AtanPositive.hi) = N3.frac (1456388663041) 1099511627776 := root129_rup_cert (1456388663041 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G037082P00AtanValue.lo = N3.frac (1456388663039) (1099511627776) := rfl
  have hBridge20 : q11EdgeS003G037082P00AtanValue.hi = N3.frac (1456388663041) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1456388663039 : Int) * 1099511627776 = (1456388663039 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G037082P00AtanPositive.lo) = q11EdgeS003G037082P00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1456388663041 : Int) * 1099511627776 = (1456388663041 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G037082P00AtanPositive.hi) = q11EdgeS003G037082P00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G037082P00 : EV := ⟨⟨((151949523703 : Rat) / 1099511627776), ((151949523707 : Rat) / 1099511627776)⟩, ⟨((808590873047 : Rat) / 1099511627776), ((101073859131 : Rat) / 137438953472)⟩, ⟨((1456388663039 : Rat) / 1099511627776), ((1456388663041 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS003G037082P00AtU_exact : edge q11EdgeS003G037082P00U q11EdgeS003G037082Y = q11EdgeS003G037082P00 := by
  refine q11Edge082_exact q11EdgeS003G037082P00U q11EdgeS003G037082Y q11EdgeS003G037082P00LogArgument q11EdgeS003G037082P00AtanArgument q11EdgeS003G037082P00LogValue q11EdgeS003G037082P00AtanValue q11EdgeS003G037082P00
    q11EdgeS003G037082P00LogArgument_exact q11EdgeS003G037082P00AtanArgument_exact q11EdgeS003G037082P00LogValue_exact q11EdgeS003G037082P00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G037082P00U = N3.frac (10672202932707740420751) (5274355490485406245000) := rfl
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
  have hInt18 : (0 : Int) * 5274355490485406245000 ≤ (10672202932707740420751 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10672202932707740420751 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G037082P00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1054871098097081249 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1054871098097081248 rfl
  have hInt22 : (0 : Int) * 1054871098097081249 ≤ (536422898030000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 536422898030000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G037082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G037082P00LogValue.lo = N3.frac (808590873047) (549755813888) := rfl
  have hBridge25 : q11EdgeS003G037082P00LogValue.hi = N3.frac (101073859131) (68719476736) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (808590873047 : Int) * (1099511627776 : Int) = (808590873047 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G037082P00LogValue.lo) = N3.frac (808590873047) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (101073859131 : Int) * (137438953472 : Int) = (101073859131 : Int) * 2 * 68719476736 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G037082P00LogValue.hi) = N3.frac (101073859131) (137438953472) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G037082P00AtanValue.lo = N3.frac (1456388663039) (1099511627776) := rfl
  have hBridge37 : q11EdgeS003G037082P00AtanValue.hi = N3.frac (1456388663041) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((808590873047 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-290920754729 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G037082P00LogValue.lo) - (1 : Rat)) = N3.frac (-290920754729) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5274355490485406245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5799215190812891900812585861120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (10672202932707740420751 : Int) * (-290920754729 : Int) * (5799215190812891900812585861120000 : Int) = (-3104765331804383042785100932981479 : Int) * 5274355490485406245000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS003G037082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G037082P00LogValue.lo) - (1 : Rat))) = N3.frac (-3104765331804383042785100932981479) (5799215190812891900812585861120000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1054871098097081249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (9061273735645143595019665408 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (536422898030000000 : Int) * (1456388663039 : Int) * (9061273735645143595019665408 : Int) = (6103439275667324429009140625 : Int) * 1054871098097081249 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS003G037082Y * q11EdgeS003G037082P00AtanValue.lo) = N3.frac (6103439275667324429009140625) (9061273735645143595019665408) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (5799215190812891900812585861120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (9061273735645143595019665408 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (5799215190812891900812585861120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-3104765331804383042785100932981479 : Int) * 9061273735645143595019665408 + (6103439275667324429009140625 : Int) * 5799215190812891900812585861120000) * (5799215190812891900812585861120000 : Int) = (801435804622704591780749067018521 : Int) * 5799215190812891900812585861120000 * 9061273735645143595019665408 := rfl
  have hBridge57 : ((q11EdgeS003G037082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G037082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS003G037082Y * q11EdgeS003G037082P00AtanValue.lo)) = N3.frac (801435804622704591780749067018521) (5799215190812891900812585861120000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((101073859131 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (-36365094341 : Int) * 137438953472 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G037082P00LogValue.hi) - (1 : Rat)) = N3.frac (-36365094341) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5274355490485406245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (724901898851611487601573232640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (10672202932707740420751 : Int) * (-36365094341 : Int) * (724901898851611487601573232640000 : Int) = (-388095666474213854981549149070091 : Int) * 5274355490485406245000 * 137438953472 := rfl
  have hBridge67 : (q11EdgeS003G037082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G037082P00LogValue.hi) - (1 : Rat))) = N3.frac (-388095666474213854981549149070091) (724901898851611487601573232640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1054871098097081249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (9061273735645143595019665408 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (536422898030000000 : Int) * (1456388663041 : Int) * (9061273735645143595019665408 : Int) = (6103439275675706036790859375 : Int) * 1054871098097081249 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS003G037082Y * q11EdgeS003G037082P00AtanValue.hi) = N3.frac (6103439275675706036790859375) (9061273735645143595019665408) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (724901898851611487601573232640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (9061273735645143595019665408 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (724901898851611487601573232640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-388095666474213854981549149070091 : Int) * 9061273735645143595019665408 + (6103439275675706036790859375 : Int) * 724901898851611487601573232640000) * (724901898851611487601573232640000 : Int) = (100179475579842627961719600929909 : Int) * 724901898851611487601573232640000 * 9061273735645143595019665408 := rfl
  have hBridge77 : ((q11EdgeS003G037082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G037082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS003G037082Y * q11EdgeS003G037082P00AtanValue.hi)) = N3.frac (100179475579842627961719600929909) (724901898851611487601573232640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (5799215190812891900812585861120000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (151949523703 : Int) * 5799215190812891900812585861120000 ≤ (801435804622704591780749067018521 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3457045515942256913151233722679296 rfl
  have hInt80 : (801435804622704591780749067018521 : Int) * 1099511627776 < ((151949523703 : Int)+1) * 5799215190812891900812585861120000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2342169674870634987661352138440703 rfl
  have hBridge81 : (rdn ((q11EdgeS003G037082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G037082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS003G037082Y * q11EdgeS003G037082P00AtanValue.lo))) = N3.frac (151949523703) 1099511627776 := root129_rdn_cert (151949523703 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (724901898851611487601573232640000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((151949523707 : Int)-1) * 724901898851611487601573232640000 < (100179475579842627961719600929909 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 461455412486714438602634909712383 rfl
  have hInt84 : (100179475579842627961719600929909 : Int) * 1099511627776 ≤ (151949523707 : Int) * 724901898851611487601573232640000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 263446486364897048998938322927616 rfl
  have hBridge85 : (rup ((q11EdgeS003G037082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G037082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS003G037082Y * q11EdgeS003G037082P00AtanValue.hi))) = N3.frac (151949523707) 1099511627776 := root129_rup_cert (151949523707 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G037082P00.g.lo = N3.frac (151949523703) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (151949523703 : Int) * 1099511627776 = (151949523703 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G037082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G037082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS003G037082Y * q11EdgeS003G037082P00AtanValue.lo))) = q11EdgeS003G037082P00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G037082P00.g.hi = N3.frac (151949523707) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (151949523707 : Int) * 1099511627776 = (151949523707 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G037082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G037082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS003G037082Y * q11EdgeS003G037082P00AtanValue.hi))) = q11EdgeS003G037082P00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G037082P00.l.lo = N3.frac (808590873047) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (808590873047 : Int) * 1099511627776 = (808590873047 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G037082P00LogValue.lo) = q11EdgeS003G037082P00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G037082P00.l.hi = N3.frac (101073859131) (137438953472) := rfl
  have hInt102 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (101073859131 : Int) * 137438953472 = (101073859131 : Int) * 137438953472 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G037082P00LogValue.hi) = q11EdgeS003G037082P00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G037082P00.a.lo = N3.frac (1456388663039) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1456388663039 : Int) * 1099511627776 = (1456388663039 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS003G037082P00AtanValue.lo = q11EdgeS003G037082P00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G037082P00.a.hi = N3.frac (1456388663041) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1456388663041 : Int) * 1099511627776 = (1456388663041 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS003G037082P00AtanValue.hi = q11EdgeS003G037082P00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G037082P00_exact : edge (q11EdgeS003G037082X - pinnedEdge 0) q11EdgeS003G037082Y = q11EdgeS003G037082P00 := by
  rw [q11EdgeS003G037082P00U_exact]
  exact q11EdgeS003G037082P00AtU_exact

end Li2Lean.P0.Q11Data
end
