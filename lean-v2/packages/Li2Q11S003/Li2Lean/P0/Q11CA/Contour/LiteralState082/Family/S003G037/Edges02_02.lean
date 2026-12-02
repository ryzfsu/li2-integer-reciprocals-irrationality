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
def q11EdgeS003G037082P02U : Rat := ((9353614060086388859501 : Rat) / 5274355490485406245000)
def q11EdgeS003G037082P02LogArgument : Rat := ((94683834123318374148741799403165883517969001 : Rat) / 27818825840013550286627689322685000025000000)
def q11EdgeS003G037082P02AtanArgument : Rat := ((9353614060086388859501 : Rat) / 2682114490150000000000)
theorem q11EdgeS003G037082P02U_exact : q11EdgeS003G037082X - pinnedEdge 2 = q11EdgeS003G037082P02U := by
  have hBridge1 : q11EdgeS003G037082X = N3.frac (11990791805329091982001) (5274355490485406245000) := rfl
  have hBridge2 : pinnedEdge 2 = N3.frac (16) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5274355490485406245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5274355490485406245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((11990791805329091982001 : Int) * 32 - (16 : Int) * 5274355490485406245000) * (5274355490485406245000 : Int) = (9353614060086388859501 : Int) * 5274355490485406245000 * 32 := rfl
  have hBridge7 : (q11EdgeS003G037082X - pinnedEdge 2) = N3.frac (9353614060086388859501) (5274355490485406245000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G037082P02U = N3.frac (9353614060086388859501) (5274355490485406245000) := rfl
  have hInt9 : (5274355490485406245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5274355490485406245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (9353614060086388859501 : Int) * 5274355490485406245000 = (9353614060086388859501 : Int) * 5274355490485406245000 := rfl
  have hBridge12 : (q11EdgeS003G037082X - pinnedEdge 2) = q11EdgeS003G037082P02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G037082P02LogArgument_exact : q11EdgeS003G037082P02U ^ 2 + q11EdgeS003G037082Y ^ 2 = q11EdgeS003G037082P02LogArgument := by
  have hBridge1 : q11EdgeS003G037082P02U = N3.frac (9353614060086388859501) (5274355490485406245000) := rfl
  have hInt2 : (5274355490485406245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5274355490485406245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (27818825840013550286627689322685000025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (9353614060086388859501 : Int) * (9353614060086388859501 : Int) * (27818825840013550286627689322685000025000000 : Int) = (87490095985045779701719299403165883517969001 : Int) * 5274355490485406245000 * 5274355490485406245000 := rfl
  have hBridge6 : (q11EdgeS003G037082P02U * q11EdgeS003G037082P02U) = N3.frac (87490095985045779701719299403165883517969001) (27818825840013550286627689322685000025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G037082P02U ^ 2) = (q11EdgeS003G037082P02U * q11EdgeS003G037082P02U) := pow_two q11EdgeS003G037082P02U
  have hBridge8 : (q11EdgeS003G037082P02U ^ 2) = N3.frac (87490095985045779701719299403165883517969001) (27818825840013550286627689322685000025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((87490095985045779701719299403165883517969001 : Int) * 1112753033600542011465107572907400001 + (287749525530903777880900000000000000 : Int) * 27818825840013550286627689322685000025000000) * (27818825840013550286627689322685000025000000 : Int) = (94683834123318374148741799403165883517969001 : Int) * 27818825840013550286627689322685000025000000 * 1112753033600542011465107572907400001 := rfl
  have hBridge21 : ((q11EdgeS003G037082P02U ^ 2) + (q11EdgeS003G037082Y ^ 2)) = N3.frac (94683834123318374148741799403165883517969001) (27818825840013550286627689322685000025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G037082P02LogArgument = N3.frac (94683834123318374148741799403165883517969001) (27818825840013550286627689322685000025000000) := rfl
  have hInt23 : (27818825840013550286627689322685000025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (27818825840013550286627689322685000025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (94683834123318374148741799403165883517969001 : Int) * 27818825840013550286627689322685000025000000 = (94683834123318374148741799403165883517969001 : Int) * 27818825840013550286627689322685000025000000 := rfl
  have hBridge26 : ((q11EdgeS003G037082P02U ^ 2) + (q11EdgeS003G037082Y ^ 2)) = q11EdgeS003G037082P02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G037082P02AtanArgument_exact : q11EdgeS003G037082P02U / q11EdgeS003G037082Y = q11EdgeS003G037082P02AtanArgument := by
  have hBridge1 : q11EdgeS003G037082P02U = N3.frac (9353614060086388859501) (5274355490485406245000) := rfl
  have hBridge2 : q11EdgeS003G037082Y = N3.frac (536422898030000000) (1054871098097081249) := rfl
  have hInt3 : (5274355490485406245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1054871098097081249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2682114490150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (536422898030000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (9353614060086388859501 : Int) * 1054871098097081249 * (2682114490150000000000 : Int) = (9353614060086388859501 : Int) * 5274355490485406245000 * (536422898030000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G037082P02U / q11EdgeS003G037082Y) = N3.frac (9353614060086388859501) (2682114490150000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G037082P02AtanArgument = N3.frac (9353614060086388859501) (2682114490150000000000) := rfl
  have hInt10 : (2682114490150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2682114490150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (9353614060086388859501 : Int) * 2682114490150000000000 = (9353614060086388859501 : Int) * 2682114490150000000000 := rfl
  have hBridge13 : (q11EdgeS003G037082P02U / q11EdgeS003G037082Y) = q11EdgeS003G037082P02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G037082P02LogK : Int := 2
def q11EdgeS003G037082P02LogDown : Rat := ((935571267275 : Rat) / 1099511627776)
def q11EdgeS003G037082P02LogUp : Rat := ((233892816819 : Rat) / 274877906944)
def q11EdgeS003G037082P02LogY : Rat := ((-163940360501 : Rat) / 2035082895051)
theorem q11EdgeS003G037082P02LogK_exact : logRed q11EdgeS003G037082P02LogArgument = q11EdgeS003G037082P02LogK := by
  have hBridge1 : q11EdgeS003G037082P02LogArgument = N3.frac (94683834123318374148741799403165883517969001) (27818825840013550286627689322685000025000000) := rfl
  have hInt2 : (27818825840013550286627689322685000025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (1829440782380369025744518861937011018031001 : Int) * 94683834123318374148741799403165883517969001 + (-6226663503827172150040463084712773260775743 : Int) * 27818825840013550286627689322685000025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G037082P02LogArgument.num = (94683834123318374148741799403165883517969001 : Int) ∧ q11EdgeS003G037082P02LogArgument.den = (27818825840013550286627689322685000025000000 : Nat) := N3.canonical hInt2 (1829440782380369025744518861937011018031001) (-6226663503827172150040463084712773260775743) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 146 ≤ 94683834123318374148741799403165883517969001 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (94683834123318374148741799403165883517969001 : Nat) < 2 ^ (146 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 94683834123318374148741799403165883517969001 = 146 := N3.log2 hInt5 hInt6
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
  have hInt21 : (94683834123318374148741799403165883517969001 : Int) * 1 * (111275303360054201146510757290740000100000000 : Int) = (94683834123318374148741799403165883517969001 : Int) * 27818825840013550286627689322685000025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS003G037082P02LogArgument / pow2z (2 : Int)) = N3.frac (94683834123318374148741799403165883517969001) (111275303360054201146510757290740000100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt41 : (94683834123318374148741799403165883517969001 : Int) * 3 ≤ (4 : Int) * 111275303360054201146510757290740000100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 161049711070261682139817630953462349846092997 rfl
  have hBridge42 : (q11EdgeS003G037082P02LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (111275303360054201146510757290740000100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 111275303360054201146510757290740000099999999 rfl
  have hInt45 : (2 : Int) * 111275303360054201146510757290740000100000000 ≤ (94683834123318374148741799403165883517969001 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 61500895649846720153203883628017650353907003 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G037082P02LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (146 : Int) - 144 = 2 := rfl
  have he : (Nat.log2 q11EdgeS003G037082P02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G037082P02LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 94683834123318374148741799403165883517969001 : Int) - (Nat.log2 27818825840013550286627689322685000025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G037082P02LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS003G037082P02LogDown_exact : rdn (q11EdgeS003G037082P02LogArgument / pow2z q11EdgeS003G037082P02LogK) = q11EdgeS003G037082P02LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G037082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G037082P02LogK]
  have hBridge8 : pow2z q11EdgeS003G037082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G037082P02LogArgument = N3.frac (94683834123318374148741799403165883517969001) (27818825840013550286627689322685000025000000) := rfl
  have hInt10 : (27818825840013550286627689322685000025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (111275303360054201146510757290740000100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (94683834123318374148741799403165883517969001 : Int) * 1 * (111275303360054201146510757290740000100000000 : Int) = (94683834123318374148741799403165883517969001 : Int) * 27818825840013550286627689322685000025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G037082P02LogArgument / pow2z q11EdgeS003G037082P02LogK) = N3.frac (94683834123318374148741799403165883517969001) (111275303360054201146510757290740000100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (111275303360054201146510757290740000100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (935571267275 : Int) * 111275303360054201146510757290740000100000000 ≤ (94683834123318374148741799403165883517969001 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 26584899644067061188618358500678907518571776 rfl
  have hInt18 : (94683834123318374148741799403165883517969001 : Int) * 1099511627776 < ((935571267275 : Int)+1) * 111275303360054201146510757290740000100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 84690403715987139957892398790061092581428223 rfl
  have hBridge19 : (rdn (q11EdgeS003G037082P02LogArgument / pow2z q11EdgeS003G037082P02LogK)) = N3.frac (935571267275) 1099511627776 := root129_rdn_cert (935571267275 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G037082P02LogDown = N3.frac (935571267275) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (935571267275 : Int) * 1099511627776 = (935571267275 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G037082P02LogArgument / pow2z q11EdgeS003G037082P02LogK)) = q11EdgeS003G037082P02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G037082P02LogUp_exact : rup (q11EdgeS003G037082P02LogArgument / pow2z q11EdgeS003G037082P02LogK) = q11EdgeS003G037082P02LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G037082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G037082P02LogK]
  have hBridge8 : pow2z q11EdgeS003G037082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G037082P02LogArgument = N3.frac (94683834123318374148741799403165883517969001) (27818825840013550286627689322685000025000000) := rfl
  have hInt10 : (27818825840013550286627689322685000025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (111275303360054201146510757290740000100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (94683834123318374148741799403165883517969001 : Int) * 1 * (111275303360054201146510757290740000100000000 : Int) = (94683834123318374148741799403165883517969001 : Int) * 27818825840013550286627689322685000025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G037082P02LogArgument / pow2z q11EdgeS003G037082P02LogK) = N3.frac (94683834123318374148741799403165883517969001) (111275303360054201146510757290740000100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (111275303360054201146510757290740000100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((935571267276 : Int)-1) * 111275303360054201146510757290740000100000000 < (94683834123318374148741799403165883517969001 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26584899644067061188618358500678907518571775 rfl
  have hInt18 : (94683834123318374148741799403165883517969001 : Int) * 1099511627776 ≤ (935571267276 : Int) * 111275303360054201146510757290740000100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 84690403715987139957892398790061092581428224 rfl
  have hBridge19 : (rup (q11EdgeS003G037082P02LogArgument / pow2z q11EdgeS003G037082P02LogK)) = N3.frac (935571267276) 1099511627776 := root129_rup_cert (935571267276 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G037082P02LogUp = N3.frac (233892816819) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (935571267276 : Int) * 274877906944 = (233892816819 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G037082P02LogArgument / pow2z q11EdgeS003G037082P02LogK)) = q11EdgeS003G037082P02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G037082P02LogY_exact : logCoordinate q11EdgeS003G037082P02LogDown = q11EdgeS003G037082P02LogY := by
  have hBridge1 : q11EdgeS003G037082P02LogDown = N3.frac (935571267275) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((935571267275 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-163940360501 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS003G037082P02LogDown - (1 : Rat)) = N3.frac (-163940360501) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((935571267275 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2035082895051 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS003G037082P02LogDown + (1 : Rat)) = N3.frac (2035082895051) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2035082895051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2035082895051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-163940360501 : Int) * 1099511627776 * (2035082895051 : Int) = (-163940360501 : Int) * 1099511627776 * (2035082895051 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G037082P02LogDown - (1 : Rat)) / (q11EdgeS003G037082P02LogDown + (1 : Rat))) = N3.frac (-163940360501) (2035082895051) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G037082P02LogDown = ((q11EdgeS003G037082P02LogDown - (1 : Rat)) / (q11EdgeS003G037082P02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G037082P02LogDown = N3.frac (-163940360501) (2035082895051) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G037082P02LogY = N3.frac (-163940360501) (2035082895051) := rfl
  have hInt23 : (2035082895051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2035082895051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-163940360501 : Int) * 2035082895051 = (-163940360501 : Int) * 2035082895051 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G037082P02LogDown = q11EdgeS003G037082P02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G037082P02LogH0 : Rat := ((17412458787875809898070457221438849808089243191683421357193498630396222540758879907899321635715702915070199654958068738969156 : Rat) / 17374727652270187422817732866144568596320698308770400087904953692001608033348294551150824348536729719405140386940295703305755)
def q11EdgeS003G037082P02LogH1 : Rat := ((1403873916224314245264090211190408303389911720932904311493904574695733323967720444660350821274292401 : Rat) / 4195210893202654499046404893947437670461482547346549197145987565800273306989602463049526134103192755)
def q11EdgeS003G037082P02LogH2 : Rat := ((203534574897445819227745180210717589612654806983885534769724555224189558816 : Rat) / 1012953687141485607829109851399124769291508573839716103914525351825686879755)
def q11EdgeS003G037082P02LogH3 : Rat := ((7023529945892110631043428501352168411696471053573 : Rat) / 48916500191017451242554918804698068775175714873351)
def q11EdgeS003G037082P02LogH4 : Rat := ((565420669916438701876020 : Rat) / 5061909587446750475913179)
def q11EdgeS003G037082P02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G037082P02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G037082P02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G037082P02LogP1 : Rat := ((26876441801197840971001 : Rat) / 4141562389729159480292601)
def q11EdgeS003G037082P02LogP2 : Rat := ((722343123893174646286962551475408618522942001 : Rat) / 17152539028019106279856919580868153986100575345201)
def q11EdgeS003G037082P02LogP3 : Rat := ((19414012929810349987087231075213173808896480559436806640873045913001 : Rat) / 71038310526805484185418093474743814989274627256291778716083596102061157801)
def q11EdgeS003G037082P02LogP4 : Rat := ((521779588635750256564450716003430505150912391358850316346885223829901294252597572409884001 : Rat) / 294209595107718627205851771783326797668727347476251502137510816302876309840829263642434300313730401)
def q11EdgeS003G037082P02LogP5 : Rat := ((14023578747021692138989477049859825092028855989591956273115017514312284254378921344061051194329592659327614855001 : Rat) / 1218487393795571585496308538664684031430282738537144941229698051127385498442607669820966902364913512789451403759449309063001)
def q11EdgeS003G037082P02LogP6 : Rat := ((376903898038843449294309641391570531084418489704025487566204696581362000518170422636442188500176880693366397799527607419487749660826001 : Rat) / 5046441562502842868051674175568449584600659143005194198203785583986163166719730703675323629048834324229558253582794255573578146543544723680623155601)
theorem q11EdgeS003G037082P02LogH6_exact : hsum (q11EdgeS003G037082P02LogY ^ 2) 6 0 = q11EdgeS003G037082P02LogH6 := by
  have hBridge1 : q11EdgeS003G037082P02LogY = N3.frac (-163940360501) (2035082895051) := rfl
  have hInt2 : (2035082895051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2035082895051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4141562389729159480292601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-163940360501 : Int) * (-163940360501 : Int) * (4141562389729159480292601 : Int) = (26876441801197840971001 : Int) * 2035082895051 * 2035082895051 := rfl
  have hBridge6 : (q11EdgeS003G037082P02LogY * q11EdgeS003G037082P02LogY) = N3.frac (26876441801197840971001) (4141562389729159480292601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G037082P02LogY ^ 2) = (q11EdgeS003G037082P02LogY * q11EdgeS003G037082P02LogY) := pow_two q11EdgeS003G037082P02LogY
  have hBridge8 : (q11EdgeS003G037082P02LogY ^ 2) = N3.frac (26876441801197840971001) (4141562389729159480292601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G037082P02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G037082P02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G037082P02LogH5_exact : hsum (q11EdgeS003G037082P02LogY ^ 2) 5 1 = q11EdgeS003G037082P02LogH5 := by
  have hBridge1 : q11EdgeS003G037082P02LogY = N3.frac (-163940360501) (2035082895051) := rfl
  have hInt2 : (2035082895051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2035082895051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4141562389729159480292601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-163940360501 : Int) * (-163940360501 : Int) * (4141562389729159480292601 : Int) = (26876441801197840971001 : Int) * 2035082895051 * 2035082895051 := rfl
  have hBridge6 : (q11EdgeS003G037082P02LogY * q11EdgeS003G037082P02LogY) = N3.frac (26876441801197840971001) (4141562389729159480292601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G037082P02LogY ^ 2) = (q11EdgeS003G037082P02LogY * q11EdgeS003G037082P02LogY) := pow_two q11EdgeS003G037082P02LogY
  have hBridge8 : (q11EdgeS003G037082P02LogY ^ 2) = N3.frac (26876441801197840971001) (4141562389729159480292601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G037082P02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G037082P02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4141562389729159480292601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (26876441801197840971001 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4141562389729159480292601 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G037082P02LogY ^ 2) * q11EdgeS003G037082P02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G037082P02LogY ^ 2) * q11EdgeS003G037082P02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G037082P02LogY ^ 2) * q11EdgeS003G037082P02LogH6)) = q11EdgeS003G037082P02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G037082P02LogY ^ 2) 5 0 q11EdgeS003G037082P02LogH6 q11EdgeS003G037082P02LogH5 q11EdgeS003G037082P02LogH6_exact hBridge32
theorem q11EdgeS003G037082P02LogH4_exact : hsum (q11EdgeS003G037082P02LogY ^ 2) 4 2 = q11EdgeS003G037082P02LogH4 := by
  have hBridge1 : q11EdgeS003G037082P02LogY = N3.frac (-163940360501) (2035082895051) := rfl
  have hInt2 : (2035082895051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2035082895051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4141562389729159480292601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-163940360501 : Int) * (-163940360501 : Int) * (4141562389729159480292601 : Int) = (26876441801197840971001 : Int) * 2035082895051 * 2035082895051 := rfl
  have hBridge6 : (q11EdgeS003G037082P02LogY * q11EdgeS003G037082P02LogY) = N3.frac (26876441801197840971001) (4141562389729159480292601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G037082P02LogY ^ 2) = (q11EdgeS003G037082P02LogY * q11EdgeS003G037082P02LogY) := pow_two q11EdgeS003G037082P02LogY
  have hBridge8 : (q11EdgeS003G037082P02LogY ^ 2) = N3.frac (26876441801197840971001) (4141562389729159480292601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G037082P02LogH4 = N3.frac (565420669916438701876020) (5061909587446750475913179) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G037082P02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4141562389729159480292601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (45557186287020754283218611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (26876441801197840971001 : Int) * (1 : Int) * (45557186287020754283218611 : Int) = (26876441801197840971001 : Int) * 4141562389729159480292601 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G037082P02LogY ^ 2) * q11EdgeS003G037082P02LogH5) = N3.frac (26876441801197840971001) (45557186287020754283218611) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (45557186287020754283218611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5061909587446750475913179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 45557186287020754283218611 + (26876441801197840971001 : Int) * 9) * (5061909587446750475913179 : Int) = (565420669916438701876020 : Int) * 9 * 45557186287020754283218611 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G037082P02LogY ^ 2) * q11EdgeS003G037082P02LogH5)) = N3.frac (565420669916438701876020) (5061909587446750475913179) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5061909587446750475913179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5061909587446750475913179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (565420669916438701876020 : Int) * 5061909587446750475913179 = (565420669916438701876020 : Int) * 5061909587446750475913179 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G037082P02LogY ^ 2) * q11EdgeS003G037082P02LogH5)) = q11EdgeS003G037082P02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G037082P02LogY ^ 2) 4 1 q11EdgeS003G037082P02LogH5 q11EdgeS003G037082P02LogH4 q11EdgeS003G037082P02LogH5_exact hBridge32
theorem q11EdgeS003G037082P02LogH3_exact : hsum (q11EdgeS003G037082P02LogY ^ 2) 3 3 = q11EdgeS003G037082P02LogH3 := by
  have hBridge1 : q11EdgeS003G037082P02LogY = N3.frac (-163940360501) (2035082895051) := rfl
  have hInt2 : (2035082895051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2035082895051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4141562389729159480292601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-163940360501 : Int) * (-163940360501 : Int) * (4141562389729159480292601 : Int) = (26876441801197840971001 : Int) * 2035082895051 * 2035082895051 := rfl
  have hBridge6 : (q11EdgeS003G037082P02LogY * q11EdgeS003G037082P02LogY) = N3.frac (26876441801197840971001) (4141562389729159480292601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G037082P02LogY ^ 2) = (q11EdgeS003G037082P02LogY * q11EdgeS003G037082P02LogY) := pow_two q11EdgeS003G037082P02LogY
  have hBridge8 : (q11EdgeS003G037082P02LogY ^ 2) = N3.frac (26876441801197840971001) (4141562389729159480292601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G037082P02LogH3 = N3.frac (7023529945892110631043428501352168411696471053573) (48916500191017451242554918804698068775175714873351) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G037082P02LogH4 = N3.frac (565420669916438701876020) (5061909587446750475913179) := rfl
  have hInt19 : (4141562389729159480292601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5061909587446750475913179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (6988071455859635891793559829242581253596530696193 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (26876441801197840971001 : Int) * (565420669916438701876020 : Int) * (6988071455859635891793559829242581253596530696193 : Int) = (5065498576067819892838381729941022585705765340 : Int) * 4141562389729159480292601 * 5061909587446750475913179 := rfl
  have hBridge23 : ((q11EdgeS003G037082P02LogY ^ 2) * q11EdgeS003G037082P02LogH4) = N3.frac (5065498576067819892838381729941022585705765340) (6988071455859635891793559829242581253596530696193) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6988071455859635891793559829242581253596530696193 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (48916500191017451242554918804698068775175714873351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 6988071455859635891793559829242581253596530696193 + (5065498576067819892838381729941022585705765340 : Int) * 7) * (48916500191017451242554918804698068775175714873351 : Int) = (7023529945892110631043428501352168411696471053573 : Int) * 7 * 6988071455859635891793559829242581253596530696193 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G037082P02LogY ^ 2) * q11EdgeS003G037082P02LogH4)) = N3.frac (7023529945892110631043428501352168411696471053573) (48916500191017451242554918804698068775175714873351) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (48916500191017451242554918804698068775175714873351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (48916500191017451242554918804698068775175714873351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (7023529945892110631043428501352168411696471053573 : Int) * 48916500191017451242554918804698068775175714873351 = (7023529945892110631043428501352168411696471053573 : Int) * 48916500191017451242554918804698068775175714873351 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G037082P02LogY ^ 2) * q11EdgeS003G037082P02LogH4)) = q11EdgeS003G037082P02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G037082P02LogY ^ 2) 3 2 q11EdgeS003G037082P02LogH4 q11EdgeS003G037082P02LogH3 q11EdgeS003G037082P02LogH4_exact hBridge32
theorem q11EdgeS003G037082P02LogH2_exact : hsum (q11EdgeS003G037082P02LogY ^ 2) 2 4 = q11EdgeS003G037082P02LogH2 := by
  have hBridge1 : q11EdgeS003G037082P02LogY = N3.frac (-163940360501) (2035082895051) := rfl
  have hInt2 : (2035082895051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2035082895051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4141562389729159480292601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-163940360501 : Int) * (-163940360501 : Int) * (4141562389729159480292601 : Int) = (26876441801197840971001 : Int) * 2035082895051 * 2035082895051 := rfl
  have hBridge6 : (q11EdgeS003G037082P02LogY * q11EdgeS003G037082P02LogY) = N3.frac (26876441801197840971001) (4141562389729159480292601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G037082P02LogY ^ 2) = (q11EdgeS003G037082P02LogY * q11EdgeS003G037082P02LogY) := pow_two q11EdgeS003G037082P02LogY
  have hBridge8 : (q11EdgeS003G037082P02LogY ^ 2) = N3.frac (26876441801197840971001) (4141562389729159480292601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G037082P02LogH2 = N3.frac (203534574897445819227745180210717589612654806983885534769724555224189558816) (1012953687141485607829109851399124769291508573839716103914525351825686879755) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G037082P02LogH3 = N3.frac (7023529945892110631043428501352168411696471053573) (48916500191017451242554918804698068775175714873351) := rfl
  have hInt19 : (4141562389729159480292601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (48916500191017451242554918804698068775175714873351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (202590737428297121565821970279824953858301714767943220782905070365137375951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (26876441801197840971001 : Int) * (7023529945892110631043428501352168411696471053573 : Int) * (202590737428297121565821970279824953858301714767943220782905070365137375951 : Int) = (188767493829739532384641986178527150870618443188462797363896971810436573 : Int) * 4141562389729159480292601 * 48916500191017451242554918804698068775175714873351 := rfl
  have hBridge23 : ((q11EdgeS003G037082P02LogY ^ 2) * q11EdgeS003G037082P02LogH3) = N3.frac (188767493829739532384641986178527150870618443188462797363896971810436573) (202590737428297121565821970279824953858301714767943220782905070365137375951) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (202590737428297121565821970279824953858301714767943220782905070365137375951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1012953687141485607829109851399124769291508573839716103914525351825686879755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 202590737428297121565821970279824953858301714767943220782905070365137375951 + (188767493829739532384641986178527150870618443188462797363896971810436573 : Int) * 5) * (1012953687141485607829109851399124769291508573839716103914525351825686879755 : Int) = (203534574897445819227745180210717589612654806983885534769724555224189558816 : Int) * 5 * 202590737428297121565821970279824953858301714767943220782905070365137375951 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G037082P02LogY ^ 2) * q11EdgeS003G037082P02LogH3)) = N3.frac (203534574897445819227745180210717589612654806983885534769724555224189558816) (1012953687141485607829109851399124769291508573839716103914525351825686879755) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1012953687141485607829109851399124769291508573839716103914525351825686879755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1012953687141485607829109851399124769291508573839716103914525351825686879755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (203534574897445819227745180210717589612654806983885534769724555224189558816 : Int) * 1012953687141485607829109851399124769291508573839716103914525351825686879755 = (203534574897445819227745180210717589612654806983885534769724555224189558816 : Int) * 1012953687141485607829109851399124769291508573839716103914525351825686879755 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G037082P02LogY ^ 2) * q11EdgeS003G037082P02LogH3)) = q11EdgeS003G037082P02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G037082P02LogY ^ 2) 2 3 q11EdgeS003G037082P02LogH3 q11EdgeS003G037082P02LogH2 q11EdgeS003G037082P02LogH3_exact hBridge32
theorem q11EdgeS003G037082P02LogH1_exact : hsum (q11EdgeS003G037082P02LogY ^ 2) 1 5 = q11EdgeS003G037082P02LogH1 := by
  have hBridge1 : q11EdgeS003G037082P02LogY = N3.frac (-163940360501) (2035082895051) := rfl
  have hInt2 : (2035082895051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2035082895051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4141562389729159480292601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-163940360501 : Int) * (-163940360501 : Int) * (4141562389729159480292601 : Int) = (26876441801197840971001 : Int) * 2035082895051 * 2035082895051 := rfl
  have hBridge6 : (q11EdgeS003G037082P02LogY * q11EdgeS003G037082P02LogY) = N3.frac (26876441801197840971001) (4141562389729159480292601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G037082P02LogY ^ 2) = (q11EdgeS003G037082P02LogY * q11EdgeS003G037082P02LogY) := pow_two q11EdgeS003G037082P02LogY
  have hBridge8 : (q11EdgeS003G037082P02LogY ^ 2) = N3.frac (26876441801197840971001) (4141562389729159480292601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G037082P02LogH1 = N3.frac (1403873916224314245264090211190408303389911720932904311493904574695733323967720444660350821274292401) (4195210893202654499046404893947437670461482547346549197145987565800273306989602463049526134103192755) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G037082P02LogH2 = N3.frac (203534574897445819227745180210717589612654806983885534769724555224189558816) (1012953687141485607829109851399124769291508573839716103914525351825686879755) := rfl
  have hInt19 : (4141562389729159480292601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1012953687141485607829109851399124769291508573839716103914525351825686879755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4195210893202654499046404893947437670461482547346549197145987565800273306989602463049526134103192755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (26876441801197840971001 : Int) * (203534574897445819227745180210717589612654806983885534769724555224189558816 : Int) * (4195210893202654499046404893947437670461482547346549197145987565800273306989602463049526134103192755 : Int) = (5470285156762745581955246541262413236084205150721245778575386095642221637852956977175443239894816 : Int) * 4141562389729159480292601 * 1012953687141485607829109851399124769291508573839716103914525351825686879755 := rfl
  have hBridge23 : ((q11EdgeS003G037082P02LogY ^ 2) * q11EdgeS003G037082P02LogH2) = N3.frac (5470285156762745581955246541262413236084205150721245778575386095642221637852956977175443239894816) (4195210893202654499046404893947437670461482547346549197145987565800273306989602463049526134103192755) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4195210893202654499046404893947437670461482547346549197145987565800273306989602463049526134103192755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4195210893202654499046404893947437670461482547346549197145987565800273306989602463049526134103192755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4195210893202654499046404893947437670461482547346549197145987565800273306989602463049526134103192755 + (5470285156762745581955246541262413236084205150721245778575386095642221637852956977175443239894816 : Int) * 3) * (4195210893202654499046404893947437670461482547346549197145987565800273306989602463049526134103192755 : Int) = (1403873916224314245264090211190408303389911720932904311493904574695733323967720444660350821274292401 : Int) * 3 * 4195210893202654499046404893947437670461482547346549197145987565800273306989602463049526134103192755 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G037082P02LogY ^ 2) * q11EdgeS003G037082P02LogH2)) = N3.frac (1403873916224314245264090211190408303389911720932904311493904574695733323967720444660350821274292401) (4195210893202654499046404893947437670461482547346549197145987565800273306989602463049526134103192755) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4195210893202654499046404893947437670461482547346549197145987565800273306989602463049526134103192755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4195210893202654499046404893947437670461482547346549197145987565800273306989602463049526134103192755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1403873916224314245264090211190408303389911720932904311493904574695733323967720444660350821274292401 : Int) * 4195210893202654499046404893947437670461482547346549197145987565800273306989602463049526134103192755 = (1403873916224314245264090211190408303389911720932904311493904574695733323967720444660350821274292401 : Int) * 4195210893202654499046404893947437670461482547346549197145987565800273306989602463049526134103192755 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G037082P02LogY ^ 2) * q11EdgeS003G037082P02LogH2)) = q11EdgeS003G037082P02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G037082P02LogY ^ 2) 1 4 q11EdgeS003G037082P02LogH2 q11EdgeS003G037082P02LogH1 q11EdgeS003G037082P02LogH2_exact hBridge32
theorem q11EdgeS003G037082P02LogH0_exact : hsum (q11EdgeS003G037082P02LogY ^ 2) 0 6 = q11EdgeS003G037082P02LogH0 := by
  have hBridge1 : q11EdgeS003G037082P02LogY = N3.frac (-163940360501) (2035082895051) := rfl
  have hInt2 : (2035082895051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2035082895051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4141562389729159480292601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-163940360501 : Int) * (-163940360501 : Int) * (4141562389729159480292601 : Int) = (26876441801197840971001 : Int) * 2035082895051 * 2035082895051 := rfl
  have hBridge6 : (q11EdgeS003G037082P02LogY * q11EdgeS003G037082P02LogY) = N3.frac (26876441801197840971001) (4141562389729159480292601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G037082P02LogY ^ 2) = (q11EdgeS003G037082P02LogY * q11EdgeS003G037082P02LogY) := pow_two q11EdgeS003G037082P02LogY
  have hBridge8 : (q11EdgeS003G037082P02LogY ^ 2) = N3.frac (26876441801197840971001) (4141562389729159480292601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G037082P02LogH0 = N3.frac (17412458787875809898070457221438849808089243191683421357193498630396222540758879907899321635715702915070199654958068738969156) (17374727652270187422817732866144568596320698308770400087904953692001608033348294551150824348536729719405140386940295703305755) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G037082P02LogH1 = N3.frac (1403873916224314245264090211190408303389911720932904311493904574695733323967720444660350821274292401) (4195210893202654499046404893947437670461482547346549197145987565800273306989602463049526134103192755) := rfl
  have hInt19 : (4141562389729159480292601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4195210893202654499046404893947437670461482547346549197145987565800273306989602463049526134103192755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (17374727652270187422817732866144568596320698308770400087904953692001608033348294551150824348536729719405140386940295703305755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (26876441801197840971001 : Int) * (1403873916224314245264090211190408303389911720932904311493904574695733323967720444660350821274292401 : Int) * (17374727652270187422817732866144568596320698308770400087904953692001608033348294551150824348536729719405140386940295703305755 : Int) = (37731135605622475252724355294281211768544882913021269288544938394614507410585356748497287178973195665059268017773035663401 : Int) * 4141562389729159480292601 * 4195210893202654499046404893947437670461482547346549197145987565800273306989602463049526134103192755 := rfl
  have hBridge23 : ((q11EdgeS003G037082P02LogY ^ 2) * q11EdgeS003G037082P02LogH1) = N3.frac (37731135605622475252724355294281211768544882913021269288544938394614507410585356748497287178973195665059268017773035663401) (17374727652270187422817732866144568596320698308770400087904953692001608033348294551150824348536729719405140386940295703305755) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (17374727652270187422817732866144568596320698308770400087904953692001608033348294551150824348536729719405140386940295703305755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (17374727652270187422817732866144568596320698308770400087904953692001608033348294551150824348536729719405140386940295703305755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 17374727652270187422817732866144568596320698308770400087904953692001608033348294551150824348536729719405140386940295703305755 + (37731135605622475252724355294281211768544882913021269288544938394614507410585356748497287178973195665059268017773035663401 : Int) * 1) * (17374727652270187422817732866144568596320698308770400087904953692001608033348294551150824348536729719405140386940295703305755 : Int) = (17412458787875809898070457221438849808089243191683421357193498630396222540758879907899321635715702915070199654958068738969156 : Int) * 1 * 17374727652270187422817732866144568596320698308770400087904953692001608033348294551150824348536729719405140386940295703305755 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G037082P02LogY ^ 2) * q11EdgeS003G037082P02LogH1)) = N3.frac (17412458787875809898070457221438849808089243191683421357193498630396222540758879907899321635715702915070199654958068738969156) (17374727652270187422817732866144568596320698308770400087904953692001608033348294551150824348536729719405140386940295703305755) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (17374727652270187422817732866144568596320698308770400087904953692001608033348294551150824348536729719405140386940295703305755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (17374727652270187422817732866144568596320698308770400087904953692001608033348294551150824348536729719405140386940295703305755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (17412458787875809898070457221438849808089243191683421357193498630396222540758879907899321635715702915070199654958068738969156 : Int) * 17374727652270187422817732866144568596320698308770400087904953692001608033348294551150824348536729719405140386940295703305755 = (17412458787875809898070457221438849808089243191683421357193498630396222540758879907899321635715702915070199654958068738969156 : Int) * 17374727652270187422817732866144568596320698308770400087904953692001608033348294551150824348536729719405140386940295703305755 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G037082P02LogY ^ 2) * q11EdgeS003G037082P02LogH1)) = q11EdgeS003G037082P02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G037082P02LogY ^ 2) 0 5 q11EdgeS003G037082P02LogH1 q11EdgeS003G037082P02LogH0 q11EdgeS003G037082P02LogH1_exact hBridge32
theorem q11EdgeS003G037082P02LogP0_exact : (q11EdgeS003G037082P02LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G037082P02LogP0 := by
  have hBridge1 : q11EdgeS003G037082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G037082P02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G037082P02LogP1_exact : (q11EdgeS003G037082P02LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G037082P02LogP1 := by
  have hBridge1 : q11EdgeS003G037082P02LogP1 = N3.frac (26876441801197840971001) (4141562389729159480292601) := rfl
  have hBridge2 : q11EdgeS003G037082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G037082P02LogY = N3.frac (-163940360501) (2035082895051) := rfl
  have hInt4 : (2035082895051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2035082895051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4141562389729159480292601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-163940360501 : Int) * (-163940360501 : Int) * (4141562389729159480292601 : Int) = (26876441801197840971001 : Int) * 2035082895051 * 2035082895051 := rfl
  have hBridge8 : (q11EdgeS003G037082P02LogY * q11EdgeS003G037082P02LogY) = N3.frac (26876441801197840971001) (4141562389729159480292601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G037082P02LogY ^ 2) = (q11EdgeS003G037082P02LogY * q11EdgeS003G037082P02LogY) := pow_two q11EdgeS003G037082P02LogY
  have hBridge10 : (q11EdgeS003G037082P02LogY ^ 2) = N3.frac (26876441801197840971001) (4141562389729159480292601) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4141562389729159480292601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4141562389729159480292601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (26876441801197840971001 : Int) * (4141562389729159480292601 : Int) = (26876441801197840971001 : Int) * 1 * 4141562389729159480292601 := rfl
  have hBridge15 : (q11EdgeS003G037082P02LogP0 * (q11EdgeS003G037082P02LogY ^ 2)) = N3.frac (26876441801197840971001) (4141562389729159480292601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4141562389729159480292601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4141562389729159480292601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (26876441801197840971001 : Int) * 4141562389729159480292601 = (26876441801197840971001 : Int) * 4141562389729159480292601 := rfl
  have hBridge19 : (q11EdgeS003G037082P02LogP0 * (q11EdgeS003G037082P02LogY ^ 2)) = q11EdgeS003G037082P02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G037082P02LogY ^ 2) 0 q11EdgeS003G037082P02LogP0 q11EdgeS003G037082P02LogP1 q11EdgeS003G037082P02LogP0_exact hBridge19
theorem q11EdgeS003G037082P02LogP2_exact : (q11EdgeS003G037082P02LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G037082P02LogP2 := by
  have hBridge1 : q11EdgeS003G037082P02LogP2 = N3.frac (722343123893174646286962551475408618522942001) (17152539028019106279856919580868153986100575345201) := rfl
  have hBridge2 : q11EdgeS003G037082P02LogP1 = N3.frac (26876441801197840971001) (4141562389729159480292601) := rfl
  have hBridge3 : q11EdgeS003G037082P02LogY = N3.frac (-163940360501) (2035082895051) := rfl
  have hInt4 : (2035082895051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2035082895051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4141562389729159480292601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-163940360501 : Int) * (-163940360501 : Int) * (4141562389729159480292601 : Int) = (26876441801197840971001 : Int) * 2035082895051 * 2035082895051 := rfl
  have hBridge8 : (q11EdgeS003G037082P02LogY * q11EdgeS003G037082P02LogY) = N3.frac (26876441801197840971001) (4141562389729159480292601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G037082P02LogY ^ 2) = (q11EdgeS003G037082P02LogY * q11EdgeS003G037082P02LogY) := pow_two q11EdgeS003G037082P02LogY
  have hBridge10 : (q11EdgeS003G037082P02LogY ^ 2) = N3.frac (26876441801197840971001) (4141562389729159480292601) := hBridge9.trans hBridge8
  have hInt11 : (4141562389729159480292601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4141562389729159480292601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (17152539028019106279856919580868153986100575345201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (26876441801197840971001 : Int) * (26876441801197840971001 : Int) * (17152539028019106279856919580868153986100575345201 : Int) = (722343123893174646286962551475408618522942001 : Int) * 4141562389729159480292601 * 4141562389729159480292601 := rfl
  have hBridge15 : (q11EdgeS003G037082P02LogP1 * (q11EdgeS003G037082P02LogY ^ 2)) = N3.frac (722343123893174646286962551475408618522942001) (17152539028019106279856919580868153986100575345201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (17152539028019106279856919580868153986100575345201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (17152539028019106279856919580868153986100575345201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (722343123893174646286962551475408618522942001 : Int) * 17152539028019106279856919580868153986100575345201 = (722343123893174646286962551475408618522942001 : Int) * 17152539028019106279856919580868153986100575345201 := rfl
  have hBridge19 : (q11EdgeS003G037082P02LogP1 * (q11EdgeS003G037082P02LogY ^ 2)) = q11EdgeS003G037082P02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G037082P02LogY ^ 2) 1 q11EdgeS003G037082P02LogP1 q11EdgeS003G037082P02LogP2 q11EdgeS003G037082P02LogP1_exact hBridge19
theorem q11EdgeS003G037082P02LogP3_exact : (q11EdgeS003G037082P02LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G037082P02LogP3 := by
  have hBridge1 : q11EdgeS003G037082P02LogP3 = N3.frac (19414012929810349987087231075213173808896480559436806640873045913001) (71038310526805484185418093474743814989274627256291778716083596102061157801) := rfl
  have hBridge2 : q11EdgeS003G037082P02LogP2 = N3.frac (722343123893174646286962551475408618522942001) (17152539028019106279856919580868153986100575345201) := rfl
  have hBridge3 : q11EdgeS003G037082P02LogY = N3.frac (-163940360501) (2035082895051) := rfl
  have hInt4 : (2035082895051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2035082895051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4141562389729159480292601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-163940360501 : Int) * (-163940360501 : Int) * (4141562389729159480292601 : Int) = (26876441801197840971001 : Int) * 2035082895051 * 2035082895051 := rfl
  have hBridge8 : (q11EdgeS003G037082P02LogY * q11EdgeS003G037082P02LogY) = N3.frac (26876441801197840971001) (4141562389729159480292601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G037082P02LogY ^ 2) = (q11EdgeS003G037082P02LogY * q11EdgeS003G037082P02LogY) := pow_two q11EdgeS003G037082P02LogY
  have hBridge10 : (q11EdgeS003G037082P02LogY ^ 2) = N3.frac (26876441801197840971001) (4141562389729159480292601) := hBridge9.trans hBridge8
  have hInt11 : (17152539028019106279856919580868153986100575345201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4141562389729159480292601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (71038310526805484185418093474743814989274627256291778716083596102061157801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (722343123893174646286962551475408618522942001 : Int) * (26876441801197840971001 : Int) * (71038310526805484185418093474743814989274627256291778716083596102061157801 : Int) = (19414012929810349987087231075213173808896480559436806640873045913001 : Int) * 17152539028019106279856919580868153986100575345201 * 4141562389729159480292601 := rfl
  have hBridge15 : (q11EdgeS003G037082P02LogP2 * (q11EdgeS003G037082P02LogY ^ 2)) = N3.frac (19414012929810349987087231075213173808896480559436806640873045913001) (71038310526805484185418093474743814989274627256291778716083596102061157801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (71038310526805484185418093474743814989274627256291778716083596102061157801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (71038310526805484185418093474743814989274627256291778716083596102061157801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (19414012929810349987087231075213173808896480559436806640873045913001 : Int) * 71038310526805484185418093474743814989274627256291778716083596102061157801 = (19414012929810349987087231075213173808896480559436806640873045913001 : Int) * 71038310526805484185418093474743814989274627256291778716083596102061157801 := rfl
  have hBridge19 : (q11EdgeS003G037082P02LogP2 * (q11EdgeS003G037082P02LogY ^ 2)) = q11EdgeS003G037082P02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G037082P02LogY ^ 2) 2 q11EdgeS003G037082P02LogP2 q11EdgeS003G037082P02LogP3 q11EdgeS003G037082P02LogP2_exact hBridge19
theorem q11EdgeS003G037082P02LogP4_exact : (q11EdgeS003G037082P02LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G037082P02LogP4 := by
  have hBridge1 : q11EdgeS003G037082P02LogP4 = N3.frac (521779588635750256564450716003430505150912391358850316346885223829901294252597572409884001) (294209595107718627205851771783326797668727347476251502137510816302876309840829263642434300313730401) := rfl
  have hBridge2 : q11EdgeS003G037082P02LogP3 = N3.frac (19414012929810349987087231075213173808896480559436806640873045913001) (71038310526805484185418093474743814989274627256291778716083596102061157801) := rfl
  have hBridge3 : q11EdgeS003G037082P02LogY = N3.frac (-163940360501) (2035082895051) := rfl
  have hInt4 : (2035082895051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2035082895051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4141562389729159480292601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-163940360501 : Int) * (-163940360501 : Int) * (4141562389729159480292601 : Int) = (26876441801197840971001 : Int) * 2035082895051 * 2035082895051 := rfl
  have hBridge8 : (q11EdgeS003G037082P02LogY * q11EdgeS003G037082P02LogY) = N3.frac (26876441801197840971001) (4141562389729159480292601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G037082P02LogY ^ 2) = (q11EdgeS003G037082P02LogY * q11EdgeS003G037082P02LogY) := pow_two q11EdgeS003G037082P02LogY
  have hBridge10 : (q11EdgeS003G037082P02LogY ^ 2) = N3.frac (26876441801197840971001) (4141562389729159480292601) := hBridge9.trans hBridge8
  have hInt11 : (71038310526805484185418093474743814989274627256291778716083596102061157801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4141562389729159480292601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (294209595107718627205851771783326797668727347476251502137510816302876309840829263642434300313730401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (19414012929810349987087231075213173808896480559436806640873045913001 : Int) * (26876441801197840971001 : Int) * (294209595107718627205851771783326797668727347476251502137510816302876309840829263642434300313730401 : Int) = (521779588635750256564450716003430505150912391358850316346885223829901294252597572409884001 : Int) * 71038310526805484185418093474743814989274627256291778716083596102061157801 * 4141562389729159480292601 := rfl
  have hBridge15 : (q11EdgeS003G037082P02LogP3 * (q11EdgeS003G037082P02LogY ^ 2)) = N3.frac (521779588635750256564450716003430505150912391358850316346885223829901294252597572409884001) (294209595107718627205851771783326797668727347476251502137510816302876309840829263642434300313730401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (294209595107718627205851771783326797668727347476251502137510816302876309840829263642434300313730401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (294209595107718627205851771783326797668727347476251502137510816302876309840829263642434300313730401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (521779588635750256564450716003430505150912391358850316346885223829901294252597572409884001 : Int) * 294209595107718627205851771783326797668727347476251502137510816302876309840829263642434300313730401 = (521779588635750256564450716003430505150912391358850316346885223829901294252597572409884001 : Int) * 294209595107718627205851771783326797668727347476251502137510816302876309840829263642434300313730401 := rfl
  have hBridge19 : (q11EdgeS003G037082P02LogP3 * (q11EdgeS003G037082P02LogY ^ 2)) = q11EdgeS003G037082P02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G037082P02LogY ^ 2) 3 q11EdgeS003G037082P02LogP3 q11EdgeS003G037082P02LogP4 q11EdgeS003G037082P02LogP3_exact hBridge19
theorem q11EdgeS003G037082P02LogP5_exact : (q11EdgeS003G037082P02LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G037082P02LogP5 := by
  have hBridge1 : q11EdgeS003G037082P02LogP5 = N3.frac (14023578747021692138989477049859825092028855989591956273115017514312284254378921344061051194329592659327614855001) (1218487393795571585496308538664684031430282738537144941229698051127385498442607669820966902364913512789451403759449309063001) := rfl
  have hBridge2 : q11EdgeS003G037082P02LogP4 = N3.frac (521779588635750256564450716003430505150912391358850316346885223829901294252597572409884001) (294209595107718627205851771783326797668727347476251502137510816302876309840829263642434300313730401) := rfl
  have hBridge3 : q11EdgeS003G037082P02LogY = N3.frac (-163940360501) (2035082895051) := rfl
  have hInt4 : (2035082895051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2035082895051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4141562389729159480292601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-163940360501 : Int) * (-163940360501 : Int) * (4141562389729159480292601 : Int) = (26876441801197840971001 : Int) * 2035082895051 * 2035082895051 := rfl
  have hBridge8 : (q11EdgeS003G037082P02LogY * q11EdgeS003G037082P02LogY) = N3.frac (26876441801197840971001) (4141562389729159480292601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G037082P02LogY ^ 2) = (q11EdgeS003G037082P02LogY * q11EdgeS003G037082P02LogY) := pow_two q11EdgeS003G037082P02LogY
  have hBridge10 : (q11EdgeS003G037082P02LogY ^ 2) = N3.frac (26876441801197840971001) (4141562389729159480292601) := hBridge9.trans hBridge8
  have hInt11 : (294209595107718627205851771783326797668727347476251502137510816302876309840829263642434300313730401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4141562389729159480292601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1218487393795571585496308538664684031430282738537144941229698051127385498442607669820966902364913512789451403759449309063001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (521779588635750256564450716003430505150912391358850316346885223829901294252597572409884001 : Int) * (26876441801197840971001 : Int) * (1218487393795571585496308538664684031430282738537144941229698051127385498442607669820966902364913512789451403759449309063001 : Int) = (14023578747021692138989477049859825092028855989591956273115017514312284254378921344061051194329592659327614855001 : Int) * 294209595107718627205851771783326797668727347476251502137510816302876309840829263642434300313730401 * 4141562389729159480292601 := rfl
  have hBridge15 : (q11EdgeS003G037082P02LogP4 * (q11EdgeS003G037082P02LogY ^ 2)) = N3.frac (14023578747021692138989477049859825092028855989591956273115017514312284254378921344061051194329592659327614855001) (1218487393795571585496308538664684031430282738537144941229698051127385498442607669820966902364913512789451403759449309063001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1218487393795571585496308538664684031430282738537144941229698051127385498442607669820966902364913512789451403759449309063001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1218487393795571585496308538664684031430282738537144941229698051127385498442607669820966902364913512789451403759449309063001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (14023578747021692138989477049859825092028855989591956273115017514312284254378921344061051194329592659327614855001 : Int) * 1218487393795571585496308538664684031430282738537144941229698051127385498442607669820966902364913512789451403759449309063001 = (14023578747021692138989477049859825092028855989591956273115017514312284254378921344061051194329592659327614855001 : Int) * 1218487393795571585496308538664684031430282738537144941229698051127385498442607669820966902364913512789451403759449309063001 := rfl
  have hBridge19 : (q11EdgeS003G037082P02LogP4 * (q11EdgeS003G037082P02LogY ^ 2)) = q11EdgeS003G037082P02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G037082P02LogY ^ 2) 4 q11EdgeS003G037082P02LogP4 q11EdgeS003G037082P02LogP5 q11EdgeS003G037082P02LogP4_exact hBridge19
theorem q11EdgeS003G037082P02LogP6_exact : (q11EdgeS003G037082P02LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G037082P02LogP6 := by
  have hBridge1 : q11EdgeS003G037082P02LogP6 = N3.frac (376903898038843449294309641391570531084418489704025487566204696581362000518170422636442188500176880693366397799527607419487749660826001) (5046441562502842868051674175568449584600659143005194198203785583986163166719730703675323629048834324229558253582794255573578146543544723680623155601) := rfl
  have hBridge2 : q11EdgeS003G037082P02LogP5 = N3.frac (14023578747021692138989477049859825092028855989591956273115017514312284254378921344061051194329592659327614855001) (1218487393795571585496308538664684031430282738537144941229698051127385498442607669820966902364913512789451403759449309063001) := rfl
  have hBridge3 : q11EdgeS003G037082P02LogY = N3.frac (-163940360501) (2035082895051) := rfl
  have hInt4 : (2035082895051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2035082895051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4141562389729159480292601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-163940360501 : Int) * (-163940360501 : Int) * (4141562389729159480292601 : Int) = (26876441801197840971001 : Int) * 2035082895051 * 2035082895051 := rfl
  have hBridge8 : (q11EdgeS003G037082P02LogY * q11EdgeS003G037082P02LogY) = N3.frac (26876441801197840971001) (4141562389729159480292601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G037082P02LogY ^ 2) = (q11EdgeS003G037082P02LogY * q11EdgeS003G037082P02LogY) := pow_two q11EdgeS003G037082P02LogY
  have hBridge10 : (q11EdgeS003G037082P02LogY ^ 2) = N3.frac (26876441801197840971001) (4141562389729159480292601) := hBridge9.trans hBridge8
  have hInt11 : (1218487393795571585496308538664684031430282738537144941229698051127385498442607669820966902364913512789451403759449309063001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4141562389729159480292601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5046441562502842868051674175568449584600659143005194198203785583986163166719730703675323629048834324229558253582794255573578146543544723680623155601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14023578747021692138989477049859825092028855989591956273115017514312284254378921344061051194329592659327614855001 : Int) * (26876441801197840971001 : Int) * (5046441562502842868051674175568449584600659143005194198203785583986163166719730703675323629048834324229558253582794255573578146543544723680623155601 : Int) = (376903898038843449294309641391570531084418489704025487566204696581362000518170422636442188500176880693366397799527607419487749660826001 : Int) * 1218487393795571585496308538664684031430282738537144941229698051127385498442607669820966902364913512789451403759449309063001 * 4141562389729159480292601 := rfl
  have hBridge15 : (q11EdgeS003G037082P02LogP5 * (q11EdgeS003G037082P02LogY ^ 2)) = N3.frac (376903898038843449294309641391570531084418489704025487566204696581362000518170422636442188500176880693366397799527607419487749660826001) (5046441562502842868051674175568449584600659143005194198203785583986163166719730703675323629048834324229558253582794255573578146543544723680623155601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5046441562502842868051674175568449584600659143005194198203785583986163166719730703675323629048834324229558253582794255573578146543544723680623155601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5046441562502842868051674175568449584600659143005194198203785583986163166719730703675323629048834324229558253582794255573578146543544723680623155601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (376903898038843449294309641391570531084418489704025487566204696581362000518170422636442188500176880693366397799527607419487749660826001 : Int) * 5046441562502842868051674175568449584600659143005194198203785583986163166719730703675323629048834324229558253582794255573578146543544723680623155601 = (376903898038843449294309641391570531084418489704025487566204696581362000518170422636442188500176880693366397799527607419487749660826001 : Int) * 5046441562502842868051674175568449584600659143005194198203785583986163166719730703675323629048834324229558253582794255573578146543544723680623155601 := rfl
  have hBridge19 : (q11EdgeS003G037082P02LogP5 * (q11EdgeS003G037082P02LogY ^ 2)) = q11EdgeS003G037082P02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G037082P02LogY ^ 2) 5 q11EdgeS003G037082P02LogP5 q11EdgeS003G037082P02LogP6 q11EdgeS003G037082P02LogP5_exact hBridge19
def q11EdgeS003G037082P02LogPositive : QI := ⟨((84169697267 : Rat) / 68719476736), ((673357578137 : Rat) / 549755813888)⟩
theorem q11EdgeS003G037082P02LogPositive_exact : logPos q11EdgeS003G037082P02LogArgument q11EdgeS003G037082P02LogK = q11EdgeS003G037082P02LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G037082P02LogArgument q11EdgeS003G037082P02LogK q11EdgeS003G037082P02LogDown q11EdgeS003G037082P02LogUp q11EdgeS003G037082P02LogY q11EdgeS003G037082P02LogH0 q11EdgeS003G037082P02LogP6 q11EdgeS003G037082P02LogPositive
    q11EdgeS003G037082P02LogDown_exact q11EdgeS003G037082P02LogUp_exact q11EdgeS003G037082P02LogY_exact q11EdgeS003G037082P02LogH0_exact q11EdgeS003G037082P02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G037082P02LogDown = N3.frac (935571267275) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G037082P02LogUp = N3.frac (233892816819) (274877906944) := rfl
  have hBridge6 : q11EdgeS003G037082P02LogY = N3.frac (-163940360501) (2035082895051) := rfl
  have hBridge7 : q11EdgeS003G037082P02LogH0 = N3.frac (17412458787875809898070457221438849808089243191683421357193498630396222540758879907899321635715702915070199654958068738969156) (17374727652270187422817732866144568596320698308770400087904953692001608033348294551150824348536729719405140386940295703305755) := rfl
  have hBridge8 : q11EdgeS003G037082P02LogP6 = N3.frac (376903898038843449294309641391570531084418489704025487566204696581362000518170422636442188500176880693366397799527607419487749660826001) (5046441562502842868051674175568449584600659143005194198203785583986163166719730703675323629048834324229558253582794255573578146543544723680623155601) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (935571267275 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 935571267274 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G037082P02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2035082895051 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2035082895050 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-163940360501 : Int) * 1 < (0 : Int) * 2035082895051 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 163940360500 rfl
  have hBridge16 : q11EdgeS003G037082P02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G037082P02LogY) = N3.frac (163940360501) (2035082895051) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-163940360501) (2035082895051))
  have hInt18 : (2035082895051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (17374727652270187422817732866144568596320698308770400087904953692001608033348294551150824348536729719405140386940295703305755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (35359011051304677452886280417133840523699786061046425314949158048842723459453785828169508218965308972974923992225539331773492036429318505 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-163940360501 : Int) * (17412458787875809898070457221438849808089243191683421357193498630396222540758879907899321635715702915070199654958068738969156 : Int) * (35359011051304677452886280417133840523699786061046425314949158048842723459453785828169508218965308972974923992225539331773492036429318505 : Int) = (-2854604770893165762707014821180583823464945194824839942363384855080606479800632938217980466572581333043225117155871601105341901759707156 : Int) * 2035082895051 * 17374727652270187422817732866144568596320698308770400087904953692001608033348294551150824348536729719405140386940295703305755 := rfl
  have hBridge22 : (q11EdgeS003G037082P02LogY * q11EdgeS003G037082P02LogH0) = N3.frac (-2854604770893165762707014821180583823464945194824839942363384855080606479800632938217980466572581333043225117155871601105341901759707156) (35359011051304677452886280417133840523699786061046425314949158048842723459453785828169508218965308972974923992225539331773492036429318505) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (35359011051304677452886280417133840523699786061046425314949158048842723459453785828169508218965308972974923992225539331773492036429318505 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (35359011051304677452886280417133840523699786061046425314949158048842723459453785828169508218965308972974923992225539331773492036429318505 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-2854604770893165762707014821180583823464945194824839942363384855080606479800632938217980466572581333043225117155871601105341901759707156 : Int) * (35359011051304677452886280417133840523699786061046425314949158048842723459453785828169508218965308972974923992225539331773492036429318505 : Int) = (-5709209541786331525414029642361167646929890389649679884726769710161212959601265876435960933145162666086450234311743202210683803519414312 : Int) * 1 * 35359011051304677452886280417133840523699786061046425314949158048842723459453785828169508218965308972974923992225539331773492036429318505 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G037082P02LogY * q11EdgeS003G037082P02LogH0)) = N3.frac (-5709209541786331525414029642361167646929890389649679884726769710161212959601265876435960933145162666086450234311743202210683803519414312) (35359011051304677452886280417133840523699786061046425314949158048842723459453785828169508218965308972974923992225539331773492036429318505) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2035082895051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (5046441562502842868051674175568449584600659143005194198203785583986163166719730703675323629048834324229558253582794255573578146543544723680623155601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (10269926904723977429332349077083214034244647756469863225211028670326219642053651535558671016954049358009948605808124526754769807010823725303658407812230325830651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (163940360501 : Int) * (376903898038843449294309641391570531084418489704025487566204696581362000518170422636442188500176880693366397799527607419487749660826001 : Int) * (10269926904723977429332349077083214034244647756469863225211028670326219642053651535558671016954049358009948605808124526754769807010823725303658407812230325830651 : Int) = (61789760918720141978411436657654104168547593666027895222495891061907808642531407887973863242764394323136154094534329087852824012149055081374186501 : Int) * 2035082895051 * 5046441562502842868051674175568449584600659143005194198203785583986163166719730703675323629048834324229558253582794255573578146543544723680623155601 := rfl
  have hBridge32 : ((-q11EdgeS003G037082P02LogY) * q11EdgeS003G037082P02LogP6) = N3.frac (61789760918720141978411436657654104168547593666027895222495891061907808642531407887973863242764394323136154094534329087852824012149055081374186501) (10269926904723977429332349077083214034244647756469863225211028670326219642053651535558671016954049358009948605808124526754769807010823725303658407812230325830651) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2035082895051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2035082895051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4141562389729159480292601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-163940360501 : Int) * (-163940360501 : Int) * (4141562389729159480292601 : Int) = (26876441801197840971001 : Int) * 2035082895051 * 2035082895051 := rfl
  have hBridge37 : (q11EdgeS003G037082P02LogY * q11EdgeS003G037082P02LogY) = N3.frac (26876441801197840971001) (4141562389729159480292601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G037082P02LogY ^ 2) = (q11EdgeS003G037082P02LogY * q11EdgeS003G037082P02LogY) := pow_two q11EdgeS003G037082P02LogY
  have hBridge39 : (q11EdgeS003G037082P02LogY ^ 2) = N3.frac (26876441801197840971001) (4141562389729159480292601) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4141562389729159480292601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4141562389729159480292601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4141562389729159480292601 - (26876441801197840971001 : Int) * 1) * (4141562389729159480292601 : Int) = (4114685947927961639321600 : Int) * 1 * 4141562389729159480292601 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G037082P02LogY ^ 2)) = N3.frac (4114685947927961639321600) (4141562389729159480292601) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (10269926904723977429332349077083214034244647756469863225211028670326219642053651535558671016954049358009948605808124526754769807010823725303658407812230325830651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4141562389729159480292601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (10203280777783603041946470618531068146887021992903639435752798142148704610857544281115960271793060119915521805598448470192807977025066581290278348830258338201600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4114685947927961639321600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (61789760918720141978411436657654104168547593666027895222495891061907808642531407887973863242764394323136154094534329087852824012149055081374186501 : Int) * 4141562389729159480292601 * (10203280777783603041946470618531068146887021992903639435752798142148704610857544281115960271793060119915521805598448470192807977025066581290278348830258338201600 : Int) = (61789760918720141978411436657654104168547593666027895222495891061907808642531407887973863242764394323136154094534329087852824012149055081374186501 : Int) * 10269926904723977429332349077083214034244647756469863225211028670326219642053651535558671016954049358009948605808124526754769807010823725303658407812230325830651 * (4114685947927961639321600 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G037082P02LogY) * q11EdgeS003G037082P02LogP6) / ((1 : Rat) - (q11EdgeS003G037082P02LogY ^ 2))) = N3.frac (61789760918720141978411436657654104168547593666027895222495891061907808642531407887973863242764394323136154094534329087852824012149055081374186501) (10203280777783603041946470618531068146887021992903639435752798142148704610857544281115960271793060119915521805598448470192807977025066581290278348830258338201600) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (10203280777783603041946470618531068146887021992903639435752798142148704610857544281115960271793060119915521805598448470192807977025066581290278348830258338201600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (5101640388891801520973235309265534073443510996451819717876399071074352305428772140557980135896530059957760902799224235096403988512533290645139174415129169100800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (61789760918720141978411436657654104168547593666027895222495891061907808642531407887973863242764394323136154094534329087852824012149055081374186501 : Int) * (5101640388891801520973235309265534073443510996451819717876399071074352305428772140557980135896530059957760902799224235096403988512533290645139174415129169100800 : Int) = (61789760918720141978411436657654104168547593666027895222495891061907808642531407887973863242764394323136154094534329087852824012149055081374186501 : Int) * 1 * 10203280777783603041946470618531068146887021992903639435752798142148704610857544281115960271793060119915521805598448470192807977025066581290278348830258338201600 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G037082P02LogY) * q11EdgeS003G037082P02LogP6) / ((1 : Rat) - (q11EdgeS003G037082P02LogY ^ 2)))) = N3.frac (61789760918720141978411436657654104168547593666027895222495891061907808642531407887973863242764394323136154094534329087852824012149055081374186501) (5101640388891801520973235309265534073443510996451819717876399071074352305428772140557980135896530059957760902799224235096403988512533290645139174415129169100800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS003G037082P02LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS003G037082P02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS003G037082P02LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G037082P02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((233892816819 : Int) * 1099511627776 - (935571267275 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS003G037082P02LogUp - q11EdgeS003G037082P02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (935571267275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (935571267275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (935571267275 : Int) = (1 : Int) * 1099511627776 * (935571267275 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G037082P02LogUp - q11EdgeS003G037082P02LogDown) / q11EdgeS003G037082P02LogDown) = N3.frac (1) (935571267275) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (35359011051304677452886280417133840523699786061046425314949158048842723459453785828169508218965308972974923992225539331773492036429318505 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (5101640388891801520973235309265534073443510996451819717876399071074352305428772140557980135896530059957760902799224235096403988512533290645139174415129169100800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (392826309944668717114939118813446123655150346726790118276482728472725127518015454822964470464032814616747589515540266102423107115465063379675716429964946020761600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-5709209541786331525414029642361167646929890389649679884726769710161212959601265876435960933145162666086450234311743202210683803519414312 : Int) * 5101640388891801520973235309265534073443510996451819717876399071074352305428772140557980135896530059957760902799224235096403988512533290645139174415129169100800 - (61789760918720141978411436657654104168547593666027895222495891061907808642531407887973863242764394323136154094534329087852824012149055081374186501 : Int) * 35359011051304677452886280417133840523699786061046425314949158048842723459453785828169508218965308972974923992225539331773492036429318505) * (392826309944668717114939118813446123655150346726790118276482728472725127518015454822964470464032814616747589515540266102423107115465063379675716429964946020761600 : Int) = (-63427331543488786446403755933957109963574682313455988748663855646530116184376091780976218944297716595234643520539052555180401554672757522373114908178902541356417 : Int) * 35359011051304677452886280417133840523699786061046425314949158048842723459453785828169508218965308972974923992225539331773492036429318505 * 5101640388891801520973235309265534073443510996451819717876399071074352305428772140557980135896530059957760902799224235096403988512533290645139174415129169100800 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G037082P02LogY * q11EdgeS003G037082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS003G037082P02LogY) * q11EdgeS003G037082P02LogP6) / ((1 : Rat) - (q11EdgeS003G037082P02LogY ^ 2))))) = N3.frac (-63427331543488786446403755933957109963574682313455988748663855646530116184376091780976218944297716595234643520539052555180401554672757522373114908178902541356417) (392826309944668717114939118813446123655150346726790118276482728472725127518015454822964470464032814616747589515540266102423107115465063379675716429964946020761600) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G037082P02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (392826309944668717114939118813446123655150346726790118276482728472725127518015454822964470464032814616747589515540266102423107115465063379675716429964946020761600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (7492567252057432501124174476879999611952788290534784665612845010237219381676014992198266419678360264143897810278706857727491514500905292123331383323000832000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-63427331543488786446403755933957109963574682313455988748663855646530116184376091780976218944297716595234643520539052555180401554672757522373114908178902541356417 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 392826309944668717114939118813446123655150346726790118276482728472725127518015454822964470464032814616747589515540266102423107115465063379675716429964946020761600) * (7492567252057432501124174476879999611952788290534784665612845010237219381676014992198266419678360264143897810278706857727491514500905292123331383323000832000000000000000000000 : Int) = (9177123390814587926801367838467849737122491064571808260515818087686661495635270431126901915085662992577532296540867028397448216218184953162252577354677328032027752012140541763 : Int) * 392826309944668717114939118813446123655150346726790118276482728472725127518015454822964470464032814616747589515540266102423107115465063379675716429964946020761600 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G037082P02LogY * q11EdgeS003G037082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS003G037082P02LogY) * q11EdgeS003G037082P02LogP6) / ((1 : Rat) - (q11EdgeS003G037082P02LogY ^ 2))))) + ((q11EdgeS003G037082P02LogK : Rat) * L2.lo)) = N3.frac (9177123390814587926801367838467849737122491064571808260515818087686661495635270431126901915085662992577532296540867028397448216218184953162252577354677328032027752012140541763) (7492567252057432501124174476879999611952788290534784665612845010237219381676014992198266419678360264143897810278706857727491514500905292123331383323000832000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (35359011051304677452886280417133840523699786061046425314949158048842723459453785828169508218965308972974923992225539331773492036429318505 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (5101640388891801520973235309265534073443510996451819717876399071074352305428772140557980135896530059957760902799224235096403988512533290645139174415129169100800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (392826309944668717114939118813446123655150346726790118276482728472725127518015454822964470464032814616747589515540266102423107115465063379675716429964946020761600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-5709209541786331525414029642361167646929890389649679884726769710161212959601265876435960933145162666086450234311743202210683803519414312 : Int) * 5101640388891801520973235309265534073443510996451819717876399071074352305428772140557980135896530059957760902799224235096403988512533290645139174415129169100800 + (61789760918720141978411436657654104168547593666027895222495891061907808642531407887973863242764394323136154094534329087852824012149055081374186501 : Int) * 35359011051304677452886280417133840523699786061046425314949158048842723459453785828169508218965308972974923992225539331773492036429318505) * (392826309944668717114939118813446123655150346726790118276482728472725127518015454822964470464032814616747589515540266102423107115465063379675716429964946020761600 : Int) = (-63427331543479270823222273032092434602329403581414032419239287350665851817152557978445269107482968620295257803813289587449843267993228187475243953696370916635263 : Int) * 35359011051304677452886280417133840523699786061046425314949158048842723459453785828169508218965308972974923992225539331773492036429318505 * 5101640388891801520973235309265534073443510996451819717876399071074352305428772140557980135896530059957760902799224235096403988512533290645139174415129169100800 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G037082P02LogY * q11EdgeS003G037082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G037082P02LogY) * q11EdgeS003G037082P02LogP6) / ((1 : Rat) - (q11EdgeS003G037082P02LogY ^ 2))))) = N3.frac (-63427331543479270823222273032092434602329403581414032419239287350665851817152557978445269107482968620295257803813289587449843267993228187475243953696370916635263) (392826309944668717114939118813446123655150346726790118276482728472725127518015454822964470464032814616747589515540266102423107115465063379675716429964946020761600) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (392826309944668717114939118813446123655150346726790118276482728472725127518015454822964470464032814616747589515540266102423107115465063379675716429964946020761600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (935571267275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (392826309944668717114939118813446123655150346726790118276482728472725127518015454822964470464032814616747589515540266102423107115465063379675716429964946020761600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-63427331543479270823222273032092434602329403581414032419239287350665851817152557978445269107482968620295257803813289587449843267993228187475243953696370916635263 : Int) * 935571267275 + (1 : Int) * 392826309944668717114939118813446123655150346726790118276482728472725127518015454822964470464032814616747589515540266102423107115465063379675716429964946020761600) * (392826309944668717114939118813446123655150346726790118276482728472725127518015454822964470464032814616747589515540266102423107115465063379675716429964946020761600 : Int) = (-63427331543059392270208521579381181693236106711647622943197706958303237585036549424618964924371784189159391062777104862753088053501572125179500484430179501650559 : Int) * 392826309944668717114939118813446123655150346726790118276482728472725127518015454822964470464032814616747589515540266102423107115465063379675716429964946020761600 * 935571267275 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G037082P02LogY * q11EdgeS003G037082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G037082P02LogY) * q11EdgeS003G037082P02LogP6) / ((1 : Rat) - (q11EdgeS003G037082P02LogY ^ 2))))) + ((q11EdgeS003G037082P02LogUp - q11EdgeS003G037082P02LogDown) / q11EdgeS003G037082P02LogDown)) = N3.frac (-63427331543059392270208521579381181693236106711647622943197706958303237585036549424618964924371784189159391062777104862753088053501572125179500484430179501650559) (392826309944668717114939118813446123655150346726790118276482728472725127518015454822964470464032814616747589515540266102423107115465063379675716429964946020761600) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G037082P02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (392826309944668717114939118813446123655150346726790118276482728472725127518015454822964470464032814616747589515540266102423107115465063379675716429964946020761600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (7492567252057432501124174476879999611952788290534784665612845010237219381676014992198266419678360264143897810278706857727491514500905292123331383323000832000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-63427331543059392270208521579381181693236106711647622943197706958303237585036549424618964924371784189159391062777104862753088053501572125179500484430179501650559 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 392826309944668717114939118813446123655150346726790118276482728472725127518015454822964470464032814616747589515540266102423107115465063379675716429964946020761600) * (7492567252057432501124174476879999611952788290534784665612845010237219381676014992198266419678360264143897810278706857727491514500905292123331383323000832000000000000000000000 : Int) = (9177123390822777970765389272764748878521272914231446818956531004665124837079143031936050785076239990634348042823254062273119768498654197726279612838603207824531288863259199677 : Int) * 392826309944668717114939118813446123655150346726790118276482728472725127518015454822964470464032814616747589515540266102423107115465063379675716429964946020761600 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G037082P02LogY * q11EdgeS003G037082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G037082P02LogY) * q11EdgeS003G037082P02LogP6) / ((1 : Rat) - (q11EdgeS003G037082P02LogY ^ 2))))) + ((q11EdgeS003G037082P02LogUp - q11EdgeS003G037082P02LogDown) / q11EdgeS003G037082P02LogDown)) + ((q11EdgeS003G037082P02LogK : Rat) * L2.hi)) = N3.frac (9177123390822777970765389272764748878521272914231446818956531004665124837079143031936050785076239990634348042823254062273119768498654197726279612838603207824531288863259199677) (7492567252057432501124174476879999611952788290534784665612845010237219381676014992198266419678360264143897810278706857727491514500905292123331383323000832000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (7492567252057432501124174476879999611952788290534784665612845010237219381676014992198266419678360264143897810278706857727491514500905292123331383323000832000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1346715156272 : Int) * 7492567252057432501124174476879999611952788290534784665612845010237219381676014992198266419678360264143897810278706857727491514500905292123331383323000832000000000000000000000 ≤ (9177123390814587926801367838467849737122491064571808260515818087686661495635270431126901915085662992577532296540867028397448216218184953162252577354677328032027752012140541763 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2757353733514642788677565903825202933679755556838382376532343924477167433798000495096168345821403390172926721089499157083516056314615377015624912871129972874706387918638809088 rfl
  have hInt115 : (9177123390814587926801367838467849737122491064571808260515818087686661495635270431126901915085662992577532296540867028397448216218184953162252577354677328032027752012140541763 : Int) * 1099511627776 < ((1346715156272 : Int)+1) * 7492567252057432501124174476879999611952788290534784665612845010237219381676014992198266419678360264143897810278706857727491514500905292123331383323000832000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4735213518542789712446608573054796678273032733696402289080501085760051947878014497102098073856956873970971089189207700643975458186289915107706470451870859125293612081361190911 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G037082P02LogY * q11EdgeS003G037082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS003G037082P02LogY) * q11EdgeS003G037082P02LogP6) / ((1 : Rat) - (q11EdgeS003G037082P02LogY ^ 2))))) + ((q11EdgeS003G037082P02LogK : Rat) * L2.lo))) = N3.frac (1346715156272) 1099511627776 := root129_rdn_cert (1346715156272 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (7492567252057432501124174476879999611952788290534784665612845010237219381676014992198266419678360264143897810278706857727491514500905292123331383323000832000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1346715156274 : Int)-1) * 7492567252057432501124174476879999611952788290534784665612845010237219381676014992198266419678360264143897810278706857727491514500905292123331383323000832000000000000000000000 < (9177123390822777970765389272764748878521272914231446818956531004665124837079143031936050785076239990634348042823254062273119768498654197726279612838603207824531288863259199677 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4269835051895421090291200455616624384520270225265961447818875000336393508955914259348214841056113252284617086286874752391448525512115323495349503136598066285383317465283428351 rfl
  have hInt119 : (9177123390822777970765389272764748878521272914231446818956531004665124837079143031936050785076239990634348042823254062273119768498654197726279612838603207824531288863259199677 : Int) * 1099511627776 ≤ (1346715156274 : Int) * 7492567252057432501124174476879999611952788290534784665612845010237219381676014992198266419678360264143897810278706857727491514500905292123331383323000832000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3222732200162011410832974021263375227432518065268823217793970009900825872720100732850051578622247011859280723991832105336042988988789968627981880186402765714616682534716571648 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G037082P02LogY * q11EdgeS003G037082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G037082P02LogY) * q11EdgeS003G037082P02LogP6) / ((1 : Rat) - (q11EdgeS003G037082P02LogY ^ 2))))) + ((q11EdgeS003G037082P02LogUp - q11EdgeS003G037082P02LogDown) / q11EdgeS003G037082P02LogDown)) + ((q11EdgeS003G037082P02LogK : Rat) * L2.hi))) = N3.frac (1346715156274) 1099511627776 := root129_rup_cert (1346715156274 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G037082P02LogPositive.lo = N3.frac (84169697267) (68719476736) := rfl
  have hBridge122 : q11EdgeS003G037082P02LogPositive.hi = N3.frac (673357578137) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1346715156272 : Int) * 68719476736 = (84169697267 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G037082P02LogY * q11EdgeS003G037082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS003G037082P02LogY) * q11EdgeS003G037082P02LogP6) / ((1 : Rat) - (q11EdgeS003G037082P02LogY ^ 2))))) + ((q11EdgeS003G037082P02LogK : Rat) * L2.lo))) = q11EdgeS003G037082P02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1346715156274 : Int) * 549755813888 = (673357578137 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G037082P02LogY * q11EdgeS003G037082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G037082P02LogY) * q11EdgeS003G037082P02LogP6) / ((1 : Rat) - (q11EdgeS003G037082P02LogY ^ 2))))) + ((q11EdgeS003G037082P02LogUp - q11EdgeS003G037082P02LogDown) / q11EdgeS003G037082P02LogDown)) + ((q11EdgeS003G037082P02LogK : Rat) * L2.hi))) = q11EdgeS003G037082P02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G037082P02LogValue : QI := ⟨((84169697267 : Rat) / 68719476736), ((673357578137 : Rat) / 549755813888)⟩
theorem q11EdgeS003G037082P02LogValue_exact : logI q11EdgeS003G037082P02LogArgument = q11EdgeS003G037082P02LogValue := by
  refine q11LogI082_exact q11EdgeS003G037082P02LogArgument q11EdgeS003G037082P02LogK q11EdgeS003G037082P02LogPositive q11EdgeS003G037082P02LogValue q11EdgeS003G037082P02LogK_exact q11EdgeS003G037082P02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G037082P02LogArgument = N3.frac (94683834123318374148741799403165883517969001) (27818825840013550286627689322685000025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (27818825840013550286627689322685000025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27818825840013550286627689322685000024999999 rfl
  have hInt7 : (0 : Int) * 27818825840013550286627689322685000025000000 < (94683834123318374148741799403165883517969001 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 94683834123318374148741799403165883517969000 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G037082P02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G037082P02LogPositive.lo = N3.frac (84169697267) (68719476736) := rfl
  have hBridge10 : q11EdgeS003G037082P02LogPositive.hi = N3.frac (673357578137) (549755813888) := rfl
  have hBridge11 : q11EdgeS003G037082P02LogValue.lo = N3.frac (84169697267) (68719476736) := rfl
  have hBridge12 : q11EdgeS003G037082P02LogValue.hi = N3.frac (673357578137) (549755813888) := rfl
  have hInt13 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (84169697267 : Int) * 68719476736 = (84169697267 : Int) * 68719476736 := rfl
  have hBridge16 : q11EdgeS003G037082P02LogPositive.lo = q11EdgeS003G037082P02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (673357578137 : Int) * 549755813888 = (673357578137 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS003G037082P02LogPositive.hi = q11EdgeS003G037082P02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G037082P02AtanMagnitude : Rat := ((9353614060086388859501 : Rat) / 2682114490150000000000)
def q11EdgeS003G037082P02AtanReduced : Rat := ((2682114490150000000000 : Rat) / 9353614060086388859501)
def q11EdgeS003G037082P02AtanRatio : Rat := ((80873170618447714147 : Rat) / 2358621807676209143412)
def q11EdgeS003G037082P02AtanDown : Rat := ((37700402489 : Rat) / 1099511627776)
def q11EdgeS003G037082P02AtanUp : Rat := ((18850201245 : Rat) / 549755813888)
def q11EdgeS003G037082P02AtanIndex : Nat := 1
theorem q11EdgeS003G037082P02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G037082P02AtanArgument = q11EdgeS003G037082P02AtanMagnitude := by
  have hBridge1 : q11EdgeS003G037082P02AtanArgument = N3.frac (9353614060086388859501) (2682114490150000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (2682114490150000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2682114490149999999999 rfl
  have hInt5 : (0 : Int) * 2682114490150000000000 ≤ (9353614060086388859501 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9353614060086388859501 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G037082P02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G037082P02AtanMagnitude = N3.frac (9353614060086388859501) (2682114490150000000000) := rfl
  have hInt8 : (2682114490150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2682114490150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (9353614060086388859501 : Int) * 2682114490150000000000 = (9353614060086388859501 : Int) * 2682114490150000000000 := rfl
  have hBridge11 : q11EdgeS003G037082P02AtanArgument = q11EdgeS003G037082P02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G037082P02AtanReduced_exact : q11AtanPArg082 q11EdgeS003G037082P02AtanMagnitude = q11EdgeS003G037082P02AtanReduced := by
  have hBridge1 : q11EdgeS003G037082P02AtanMagnitude = N3.frac (9353614060086388859501) (2682114490150000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (2682114490150000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2682114490149999999999 rfl
  have hInt5 : (1 : Int) * 2682114490150000000000 < (9353614060086388859501 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6671499569936388859500 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G037082P02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2682114490150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (9353614060086388859501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (9353614060086388859501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 2682114490150000000000 * (9353614060086388859501 : Int) = (2682114490150000000000 : Int) * 1 * (9353614060086388859501 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G037082P02AtanMagnitude) = N3.frac (2682114490150000000000) (9353614060086388859501) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G037082P02AtanReduced = N3.frac (2682114490150000000000) (9353614060086388859501) := rfl
  have hInt14 : (9353614060086388859501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9353614060086388859501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2682114490150000000000 : Int) * 9353614060086388859501 = (2682114490150000000000 : Int) * 9353614060086388859501 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G037082P02AtanMagnitude) = q11EdgeS003G037082P02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G037082P02AtanIndex_exact : atIdx q11EdgeS003G037082P02AtanReduced = q11EdgeS003G037082P02AtanIndex := by
  have hBridge1 : q11EdgeS003G037082P02AtanReduced = N3.frac (2682114490150000000000) (9353614060086388859501) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (9353614060086388859501 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9353614060086388859500 rfl
  have hInt12 : (1 : Int) * 9353614060086388859501 ≤ (2682114490150000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12103301861113611140499 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G037082P02AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (9353614060086388859501 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9353614060086388859500 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (2682114490150000000000 : Int) * 8 < (3 : Int) * 9353614060086388859501 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6603926259059166578502 rfl
  have hBridge25 : q11EdgeS003G037082P02AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS003G037082P02AtanIndex]
theorem q11EdgeS003G037082P02AtanRatio_exact : (q11EdgeS003G037082P02AtanReduced - (q11EdgeS003G037082P02AtanIndex : Rat) / 4) / (1 + q11EdgeS003G037082P02AtanReduced * ((q11EdgeS003G037082P02AtanIndex : Rat) / 4)) = q11EdgeS003G037082P02AtanRatio := by
  have hBridge1 : q11EdgeS003G037082P02AtanReduced = N3.frac (2682114490150000000000) (9353614060086388859501) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS003G037082P02AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS003G037082P02AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS003G037082P02AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G037082P02AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (9353614060086388859501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (37414456240345555438004 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((2682114490150000000000 : Int) * 4 - (1 : Int) * 9353614060086388859501) * (37414456240345555438004 : Int) = (1374843900513611140499 : Int) * 9353614060086388859501 * 4 := rfl
  have hBridge16 : (q11EdgeS003G037082P02AtanReduced - ((q11EdgeS003G037082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (1374843900513611140499) (37414456240345555438004) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (9353614060086388859501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (9353614060086388859501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2682114490150000000000 : Int) * (1 : Int) * (9353614060086388859501 : Int) = (670528622537500000000 : Int) * 9353614060086388859501 * 4 := rfl
  have hBridge22 : (q11EdgeS003G037082P02AtanReduced * ((q11EdgeS003G037082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (670528622537500000000) (9353614060086388859501) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (9353614060086388859501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9353614060086388859501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 9353614060086388859501 + (670528622537500000000 : Int) * 1) * (9353614060086388859501 : Int) = (10024142682623888859501 : Int) * 1 * 9353614060086388859501 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G037082P02AtanReduced * ((q11EdgeS003G037082P02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (10024142682623888859501) (9353614060086388859501) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (37414456240345555438004 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (9353614060086388859501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2358621807676209143412 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (10024142682623888859501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1374843900513611140499 : Int) * 9353614060086388859501 * (2358621807676209143412 : Int) = (80873170618447714147 : Int) * 37414456240345555438004 * (10024142682623888859501 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G037082P02AtanReduced - ((q11EdgeS003G037082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G037082P02AtanReduced * ((q11EdgeS003G037082P02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (80873170618447714147) (2358621807676209143412) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G037082P02AtanRatio = N3.frac (80873170618447714147) (2358621807676209143412) := rfl
  have hInt35 : (2358621807676209143412 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (2358621807676209143412 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (80873170618447714147 : Int) * 2358621807676209143412 = (80873170618447714147 : Int) * 2358621807676209143412 := rfl
  have hBridge38 : ((q11EdgeS003G037082P02AtanReduced - ((q11EdgeS003G037082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G037082P02AtanReduced * ((q11EdgeS003G037082P02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G037082P02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G037082P02AtanDown_exact : rdn q11EdgeS003G037082P02AtanRatio = q11EdgeS003G037082P02AtanDown := by
  have hBridge1 : q11EdgeS003G037082P02AtanRatio = N3.frac (80873170618447714147) (2358621807676209143412) := rfl
  have hInt2 : 0 < (2358621807676209143412 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (37700402489 : Int) * 2358621807676209143412 ≤ (80873170618447714147 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1369788299739990594604 rfl
  have hInt4 : (80873170618447714147 : Int) * 1099511627776 < ((37700402489 : Int)+1) * 2358621807676209143412 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 988833507936218548807 rfl
  have hBridge5 : (rdn q11EdgeS003G037082P02AtanRatio) = N3.frac (37700402489) 1099511627776 := root129_rdn_cert (37700402489 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G037082P02AtanDown = N3.frac (37700402489) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (37700402489 : Int) * 1099511627776 = (37700402489 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G037082P02AtanRatio) = q11EdgeS003G037082P02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G037082P02AtanUp_exact : rup q11EdgeS003G037082P02AtanRatio = q11EdgeS003G037082P02AtanUp := by
  have hBridge1 : q11EdgeS003G037082P02AtanRatio = N3.frac (80873170618447714147) (2358621807676209143412) := rfl
  have hInt2 : 0 < (2358621807676209143412 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((37700402490 : Int)-1) * 2358621807676209143412 < (80873170618447714147 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1369788299739990594603 rfl
  have hInt4 : (80873170618447714147 : Int) * 1099511627776 ≤ (37700402490 : Int) * 2358621807676209143412 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 988833507936218548808 rfl
  have hBridge5 : (rup q11EdgeS003G037082P02AtanRatio) = N3.frac (37700402490) 1099511627776 := root129_rup_cert (37700402490 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G037082P02AtanUp = N3.frac (18850201245) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (37700402490 : Int) * 549755813888 = (18850201245 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G037082P02AtanRatio) = q11EdgeS003G037082P02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G037082P02AtanH0 : Rat := ((8943991809298321948929356930832866809981677540551840722549359414324613634418890659153540933041072634138573453649248511069173 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS003G037082P02AtanH1 : Rat := ((2465326186429166814325839695717282639012134550492528486560259327130715800761559110641498704341122427 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS003G037082P02AtanH2 : Rat := ((1223397710541417510162890482426572335505167911109330417648896516342504924693 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS003G037082P02AtanH3 : Rat := ((144556482508590089776876042568506667211059157365215 : Rat) / (693 * 2 ^ 160))
def q11EdgeS003G037082P02AtanH4 : Rat := ((13285392132630427545211847 : Rat) / (99 * 2 ^ 80))
def q11EdgeS003G037082P02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G037082P02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G037082P02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G037082P02AtanP1 : Rat := ((1421320347832597395121 : Rat) / (1 * 2 ^ 80))
def q11EdgeS003G037082P02AtanP2 : Rat := ((2020151531162975646782570076336274594604641 : Rat) / (1 * 2 ^ 160))
def q11EdgeS003G037082P02AtanP3 : Rat := ((2871282476947114762433545113680418325713977024639621377457356561 : Rat) / (1 * 2 ^ 240))
def q11EdgeS003G037082P02AtanP4 : Rat := ((4081012208860114965753609389095221030328702966665863609372498797621947649947098738881 : Rat) / (1 * 2 ^ 320))
def q11EdgeS003G037082P02AtanP5 : Rat := ((5800425692206135212138743330570320870932898797522870526772535378848518988913383073874187275150704762399601 : Rat) / (1 * 2 ^ 400))
def q11EdgeS003G037082P02AtanP6 : Rat := ((8244263062423558617169708772151576604450950897062960661547467982748111517472550574120773917863444405159755123862784017889746721 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS003G037082P02AtanH6_exact : hsum (-q11EdgeS003G037082P02AtanDown ^ 2) 6 0 = q11EdgeS003G037082P02AtanH6 := by
  have hBridge1 : q11EdgeS003G037082P02AtanDown = N3.frac (37700402489) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (37700402489 : Int) * (37700402489 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1421320347832597395121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G037082P02AtanDown * q11EdgeS003G037082P02AtanDown) = N3.frac (1421320347832597395121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G037082P02AtanDown ^ 2) = (q11EdgeS003G037082P02AtanDown * q11EdgeS003G037082P02AtanDown) := pow_two q11EdgeS003G037082P02AtanDown
  have hBridge8 : (q11EdgeS003G037082P02AtanDown ^ 2) = N3.frac (1421320347832597395121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G037082P02AtanDown ^ 2)) = N3.frac (-1421320347832597395121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1421320347832597395121) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G037082P02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G037082P02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G037082P02AtanH5_exact : hsum (-q11EdgeS003G037082P02AtanDown ^ 2) 5 1 = q11EdgeS003G037082P02AtanH5 := by
  have hBridge1 : q11EdgeS003G037082P02AtanDown = N3.frac (37700402489) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (37700402489 : Int) * (37700402489 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1421320347832597395121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G037082P02AtanDown * q11EdgeS003G037082P02AtanDown) = N3.frac (1421320347832597395121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G037082P02AtanDown ^ 2) = (q11EdgeS003G037082P02AtanDown * q11EdgeS003G037082P02AtanDown) := pow_two q11EdgeS003G037082P02AtanDown
  have hBridge8 : (q11EdgeS003G037082P02AtanDown ^ 2) = N3.frac (1421320347832597395121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G037082P02AtanDown ^ 2)) = N3.frac (-1421320347832597395121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1421320347832597395121) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G037082P02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G037082P02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1421320347832597395121 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G037082P02AtanDown ^ 2)) * q11EdgeS003G037082P02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G037082P02AtanDown ^ 2)) * q11EdgeS003G037082P02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G037082P02AtanDown ^ 2)) * q11EdgeS003G037082P02AtanH6)) = q11EdgeS003G037082P02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G037082P02AtanDown ^ 2) 5 0 q11EdgeS003G037082P02AtanH6 q11EdgeS003G037082P02AtanH5 q11EdgeS003G037082P02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_fe89d2604487d7fd : q11EdgeS003G037082P02AtanH4 = N3.frac (13285392132630427545211847) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G037082P02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G037082P02AtanH4_exact : hsum (-q11EdgeS003G037082P02AtanDown ^ 2) 4 2 = q11EdgeS003G037082P02AtanH4 := by
  have hBridge1 : q11EdgeS003G037082P02AtanDown = N3.frac (37700402489) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (37700402489 : Int) * (37700402489 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1421320347832597395121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G037082P02AtanDown * q11EdgeS003G037082P02AtanDown) = N3.frac (1421320347832597395121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G037082P02AtanDown ^ 2) = (q11EdgeS003G037082P02AtanDown * q11EdgeS003G037082P02AtanDown) := pow_two q11EdgeS003G037082P02AtanDown
  have hBridge8 : (q11EdgeS003G037082P02AtanDown ^ 2) = N3.frac (1421320347832597395121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G037082P02AtanDown ^ 2)) = N3.frac (-1421320347832597395121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1421320347832597395121) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G037082P02AtanH4 = N3.frac (13285392132630427545211847) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_fe89d2604487d7fd
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G037082P02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1421320347832597395121 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-1421320347832597395121 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G037082P02AtanDown ^ 2)) * q11EdgeS003G037082P02AtanH5) = N3.frac (-1421320347832597395121) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-1421320347832597395121 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13285392132630427545211847 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G037082P02AtanDown ^ 2)) * q11EdgeS003G037082P02AtanH5)) = N3.frac (13285392132630427545211847) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13285392132630427545211847 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13285392132630427545211847 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G037082P02AtanDown ^ 2)) * q11EdgeS003G037082P02AtanH5)) = q11EdgeS003G037082P02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G037082P02AtanDown ^ 2) 4 1 q11EdgeS003G037082P02AtanH5 q11EdgeS003G037082P02AtanH4 q11EdgeS003G037082P02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_194955d2ee6e05d8 : q11EdgeS003G037082P02AtanH3 = N3.frac (144556482508590089776876042568506667211059157365215) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G037082P02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G037082P02AtanH3_exact : hsum (-q11EdgeS003G037082P02AtanDown ^ 2) 3 3 = q11EdgeS003G037082P02AtanH3 := by
  have hBridge1 : q11EdgeS003G037082P02AtanDown = N3.frac (37700402489) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (37700402489 : Int) * (37700402489 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1421320347832597395121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G037082P02AtanDown * q11EdgeS003G037082P02AtanDown) = N3.frac (1421320347832597395121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G037082P02AtanDown ^ 2) = (q11EdgeS003G037082P02AtanDown * q11EdgeS003G037082P02AtanDown) := pow_two q11EdgeS003G037082P02AtanDown
  have hBridge8 : (q11EdgeS003G037082P02AtanDown ^ 2) = N3.frac (1421320347832597395121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G037082P02AtanDown ^ 2)) = N3.frac (-1421320347832597395121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1421320347832597395121) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G037082P02AtanH3 = N3.frac (144556482508590089776876042568506667211059157365215) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_194955d2ee6e05d8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G037082P02AtanH4 = N3.frac (13285392132630427545211847) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_fe89d2604487d7fd
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-1421320347832597395121 : Int) * (13285392132630427545211847 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-18882798167042732184107981486478819268309198487 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G037082P02AtanDown ^ 2)) * q11EdgeS003G037082P02AtanH4) = N3.frac (-18882798167042732184107981486478819268309198487) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-18882798167042732184107981486478819268309198487 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144556482508590089776876042568506667211059157365215 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G037082P02AtanDown ^ 2)) * q11EdgeS003G037082P02AtanH4)) = N3.frac (144556482508590089776876042568506667211059157365215) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144556482508590089776876042568506667211059157365215 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144556482508590089776876042568506667211059157365215 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G037082P02AtanDown ^ 2)) * q11EdgeS003G037082P02AtanH4)) = q11EdgeS003G037082P02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G037082P02AtanDown ^ 2) 3 2 q11EdgeS003G037082P02AtanH4 q11EdgeS003G037082P02AtanH3 q11EdgeS003G037082P02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_4d6bea2bbe751964 : q11EdgeS003G037082P02AtanH2 = N3.frac (1223397710541417510162890482426572335505167911109330417648896516342504924693) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G037082P02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G037082P02AtanH2_exact : hsum (-q11EdgeS003G037082P02AtanDown ^ 2) 2 4 = q11EdgeS003G037082P02AtanH2 := by
  have hBridge1 : q11EdgeS003G037082P02AtanDown = N3.frac (37700402489) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (37700402489 : Int) * (37700402489 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1421320347832597395121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G037082P02AtanDown * q11EdgeS003G037082P02AtanDown) = N3.frac (1421320347832597395121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G037082P02AtanDown ^ 2) = (q11EdgeS003G037082P02AtanDown * q11EdgeS003G037082P02AtanDown) := pow_two q11EdgeS003G037082P02AtanDown
  have hBridge8 : (q11EdgeS003G037082P02AtanDown ^ 2) = N3.frac (1421320347832597395121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G037082P02AtanDown ^ 2)) = N3.frac (-1421320347832597395121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1421320347832597395121) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G037082P02AtanH2 = N3.frac (1223397710541417510162890482426572335505167911109330417648896516342504924693) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_4d6bea2bbe751964
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G037082P02AtanH3 = N3.frac (144556482508590089776876042568506667211059157365215) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_194955d2ee6e05d8
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-1421320347832597395121 : Int) * (144556482508590089776876042568506667211059157365215 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-205461070000566047666937117654039192655685885094704065875316230656116015 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G037082P02AtanDown ^ 2)) * q11EdgeS003G037082P02AtanH3) = N3.frac (-205461070000566047666937117654039192655685885094704065875316230656116015) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-205461070000566047666937117654039192655685885094704065875316230656116015 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1223397710541417510162890482426572335505167911109330417648896516342504924693 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G037082P02AtanDown ^ 2)) * q11EdgeS003G037082P02AtanH3)) = N3.frac (1223397710541417510162890482426572335505167911109330417648896516342504924693) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1223397710541417510162890482426572335505167911109330417648896516342504924693 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1223397710541417510162890482426572335505167911109330417648896516342504924693 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G037082P02AtanDown ^ 2)) * q11EdgeS003G037082P02AtanH3)) = q11EdgeS003G037082P02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G037082P02AtanDown ^ 2) 2 3 q11EdgeS003G037082P02AtanH3 q11EdgeS003G037082P02AtanH2 q11EdgeS003G037082P02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_58a44802a8987694 : q11EdgeS003G037082P02AtanH1 = N3.frac (2465326186429166814325839695717282639012134550492528486560259327130715800761559110641498704341122427) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G037082P02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G037082P02AtanH1_exact : hsum (-q11EdgeS003G037082P02AtanDown ^ 2) 1 5 = q11EdgeS003G037082P02AtanH1 := by
  have hBridge1 : q11EdgeS003G037082P02AtanDown = N3.frac (37700402489) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (37700402489 : Int) * (37700402489 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1421320347832597395121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G037082P02AtanDown * q11EdgeS003G037082P02AtanDown) = N3.frac (1421320347832597395121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G037082P02AtanDown ^ 2) = (q11EdgeS003G037082P02AtanDown * q11EdgeS003G037082P02AtanDown) := pow_two q11EdgeS003G037082P02AtanDown
  have hBridge8 : (q11EdgeS003G037082P02AtanDown ^ 2) = N3.frac (1421320347832597395121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G037082P02AtanDown ^ 2)) = N3.frac (-1421320347832597395121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1421320347832597395121) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G037082P02AtanH1 = N3.frac (2465326186429166814325839695717282639012134550492528486560259327130715800761559110641498704341122427) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_58a44802a8987694
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G037082P02AtanH2 = N3.frac (1223397710541417510162890482426572335505167911109330417648896516342504924693) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_4d6bea2bbe751964
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1421320347832597395121 : Int) * (1223397710541417510162890482426572335505167911109330417648896516342504924693 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-1738840059484330840410374908550053353989172829405462728573729903947982515080724635022506070622853 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G037082P02AtanDown ^ 2)) * q11EdgeS003G037082P02AtanH2) = N3.frac (-1738840059484330840410374908550053353989172829405462728573729903947982515080724635022506070622853) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-1738840059484330840410374908550053353989172829405462728573729903947982515080724635022506070622853 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2465326186429166814325839695717282639012134550492528486560259327130715800761559110641498704341122427 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G037082P02AtanDown ^ 2)) * q11EdgeS003G037082P02AtanH2)) = N3.frac (2465326186429166814325839695717282639012134550492528486560259327130715800761559110641498704341122427) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2465326186429166814325839695717282639012134550492528486560259327130715800761559110641498704341122427 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2465326186429166814325839695717282639012134550492528486560259327130715800761559110641498704341122427 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G037082P02AtanDown ^ 2)) * q11EdgeS003G037082P02AtanH2)) = q11EdgeS003G037082P02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G037082P02AtanDown ^ 2) 1 4 q11EdgeS003G037082P02AtanH2 q11EdgeS003G037082P02AtanH1 q11EdgeS003G037082P02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_f87ddfc6debcdb6d : q11EdgeS003G037082P02AtanH0 = N3.frac (8943991809298321948929356930832866809981677540551840722549359414324613634418890659153540933041072634138573453649248511069173) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G037082P02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G037082P02AtanH0_exact : hsum (-q11EdgeS003G037082P02AtanDown ^ 2) 0 6 = q11EdgeS003G037082P02AtanH0 := by
  have hBridge1 : q11EdgeS003G037082P02AtanDown = N3.frac (37700402489) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (37700402489 : Int) * (37700402489 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1421320347832597395121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G037082P02AtanDown * q11EdgeS003G037082P02AtanDown) = N3.frac (1421320347832597395121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G037082P02AtanDown ^ 2) = (q11EdgeS003G037082P02AtanDown * q11EdgeS003G037082P02AtanDown) := pow_two q11EdgeS003G037082P02AtanDown
  have hBridge8 : (q11EdgeS003G037082P02AtanDown ^ 2) = N3.frac (1421320347832597395121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G037082P02AtanDown ^ 2)) = N3.frac (-1421320347832597395121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1421320347832597395121) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G037082P02AtanH0 = N3.frac (8943991809298321948929356930832866809981677540551840722549359414324613634418890659153540933041072634138573453649248511069173) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_f87ddfc6debcdb6d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G037082P02AtanH1 = N3.frac (2465326186429166814325839695717282639012134550492528486560259327130715800761559110641498704341122427) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_58a44802a8987694
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1421320347832597395121 : Int) * (2465326186429166814325839695717282639012134550492528486560259327130715800761559110641498704341122427 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-3504018272816314228403000157569334570753031601418749408875256088730375869464080238180216074604951786831037236321553478667 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G037082P02AtanDown ^ 2)) * q11EdgeS003G037082P02AtanH1) = N3.frac (-3504018272816314228403000157569334570753031601418749408875256088730375869464080238180216074604951786831037236321553478667) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-3504018272816314228403000157569334570753031601418749408875256088730375869464080238180216074604951786831037236321553478667 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8943991809298321948929356930832866809981677540551840722549359414324613634418890659153540933041072634138573453649248511069173 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G037082P02AtanDown ^ 2)) * q11EdgeS003G037082P02AtanH1)) = N3.frac (8943991809298321948929356930832866809981677540551840722549359414324613634418890659153540933041072634138573453649248511069173) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8943991809298321948929356930832866809981677540551840722549359414324613634418890659153540933041072634138573453649248511069173 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8943991809298321948929356930832866809981677540551840722549359414324613634418890659153540933041072634138573453649248511069173 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G037082P02AtanDown ^ 2)) * q11EdgeS003G037082P02AtanH1)) = q11EdgeS003G037082P02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G037082P02AtanDown ^ 2) 0 5 q11EdgeS003G037082P02AtanH1 q11EdgeS003G037082P02AtanH0 q11EdgeS003G037082P02AtanH1_exact hBridge33
theorem q11EdgeS003G037082P02AtanP0_exact : (q11EdgeS003G037082P02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G037082P02AtanP0 := by
  have hBridge1 : q11EdgeS003G037082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G037082P02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_6be12982692c2961 : q11EdgeS003G037082P02AtanP1 = N3.frac (1421320347832597395121) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G037082P02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G037082P02AtanP1_exact : (q11EdgeS003G037082P02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G037082P02AtanP1 := by
  have hBridge1 : q11EdgeS003G037082P02AtanP1 = N3.frac (1421320347832597395121) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_6be12982692c2961
  have hBridge2 : q11EdgeS003G037082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G037082P02AtanDown = N3.frac (37700402489) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (37700402489 : Int) * (37700402489 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1421320347832597395121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G037082P02AtanDown * q11EdgeS003G037082P02AtanDown) = N3.frac (1421320347832597395121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G037082P02AtanDown ^ 2) = (q11EdgeS003G037082P02AtanDown * q11EdgeS003G037082P02AtanDown) := pow_two q11EdgeS003G037082P02AtanDown
  have hBridge10 : (q11EdgeS003G037082P02AtanDown ^ 2) = N3.frac (1421320347832597395121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1421320347832597395121 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1421320347832597395121 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G037082P02AtanP0 * (q11EdgeS003G037082P02AtanDown ^ 2)) = N3.frac (1421320347832597395121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1421320347832597395121 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (1421320347832597395121 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G037082P02AtanP0 * (q11EdgeS003G037082P02AtanDown ^ 2)) = q11EdgeS003G037082P02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G037082P02AtanDown ^ 2) 0 q11EdgeS003G037082P02AtanP0 q11EdgeS003G037082P02AtanP1 q11EdgeS003G037082P02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_fd560ab7879620f0 : q11EdgeS003G037082P02AtanP2 = N3.frac (2020151531162975646782570076336274594604641) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G037082P02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G037082P02AtanP2_exact : (q11EdgeS003G037082P02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G037082P02AtanP2 := by
  have hBridge1 : q11EdgeS003G037082P02AtanP2 = N3.frac (2020151531162975646782570076336274594604641) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_fd560ab7879620f0
  have hBridge2 : q11EdgeS003G037082P02AtanP1 = N3.frac (1421320347832597395121) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_6be12982692c2961
  have hBridge3 : q11EdgeS003G037082P02AtanDown = N3.frac (37700402489) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (37700402489 : Int) * (37700402489 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1421320347832597395121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G037082P02AtanDown * q11EdgeS003G037082P02AtanDown) = N3.frac (1421320347832597395121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G037082P02AtanDown ^ 2) = (q11EdgeS003G037082P02AtanDown * q11EdgeS003G037082P02AtanDown) := pow_two q11EdgeS003G037082P02AtanDown
  have hBridge10 : (q11EdgeS003G037082P02AtanDown ^ 2) = N3.frac (1421320347832597395121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1421320347832597395121 : Int) * (1421320347832597395121 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (2020151531162975646782570076336274594604641 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G037082P02AtanP1 * (q11EdgeS003G037082P02AtanDown ^ 2)) = N3.frac (2020151531162975646782570076336274594604641) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2020151531162975646782570076336274594604641 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (2020151531162975646782570076336274594604641 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G037082P02AtanP1 * (q11EdgeS003G037082P02AtanDown ^ 2)) = q11EdgeS003G037082P02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G037082P02AtanDown ^ 2) 1 q11EdgeS003G037082P02AtanP1 q11EdgeS003G037082P02AtanP2 q11EdgeS003G037082P02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_208a5e8bd28e54e2 : q11EdgeS003G037082P02AtanP3 = N3.frac (2871282476947114762433545113680418325713977024639621377457356561) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G037082P02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G037082P02AtanP3_exact : (q11EdgeS003G037082P02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G037082P02AtanP3 := by
  have hBridge1 : q11EdgeS003G037082P02AtanP3 = N3.frac (2871282476947114762433545113680418325713977024639621377457356561) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_208a5e8bd28e54e2
  have hBridge2 : q11EdgeS003G037082P02AtanP2 = N3.frac (2020151531162975646782570076336274594604641) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_fd560ab7879620f0
  have hBridge3 : q11EdgeS003G037082P02AtanDown = N3.frac (37700402489) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (37700402489 : Int) * (37700402489 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1421320347832597395121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G037082P02AtanDown * q11EdgeS003G037082P02AtanDown) = N3.frac (1421320347832597395121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G037082P02AtanDown ^ 2) = (q11EdgeS003G037082P02AtanDown * q11EdgeS003G037082P02AtanDown) := pow_two q11EdgeS003G037082P02AtanDown
  have hBridge10 : (q11EdgeS003G037082P02AtanDown ^ 2) = N3.frac (1421320347832597395121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2020151531162975646782570076336274594604641 : Int) * (1421320347832597395121 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (2871282476947114762433545113680418325713977024639621377457356561 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G037082P02AtanP2 * (q11EdgeS003G037082P02AtanDown ^ 2)) = N3.frac (2871282476947114762433545113680418325713977024639621377457356561) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2871282476947114762433545113680418325713977024639621377457356561 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (2871282476947114762433545113680418325713977024639621377457356561 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G037082P02AtanP2 * (q11EdgeS003G037082P02AtanDown ^ 2)) = q11EdgeS003G037082P02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G037082P02AtanDown ^ 2) 2 q11EdgeS003G037082P02AtanP2 q11EdgeS003G037082P02AtanP3 q11EdgeS003G037082P02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_0b4a1aa82ab06c3c : q11EdgeS003G037082P02AtanP4 = N3.frac (4081012208860114965753609389095221030328702966665863609372498797621947649947098738881) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G037082P02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G037082P02AtanP4_exact : (q11EdgeS003G037082P02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G037082P02AtanP4 := by
  have hBridge1 : q11EdgeS003G037082P02AtanP4 = N3.frac (4081012208860114965753609389095221030328702966665863609372498797621947649947098738881) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_0b4a1aa82ab06c3c
  have hBridge2 : q11EdgeS003G037082P02AtanP3 = N3.frac (2871282476947114762433545113680418325713977024639621377457356561) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_208a5e8bd28e54e2
  have hBridge3 : q11EdgeS003G037082P02AtanDown = N3.frac (37700402489) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (37700402489 : Int) * (37700402489 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1421320347832597395121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G037082P02AtanDown * q11EdgeS003G037082P02AtanDown) = N3.frac (1421320347832597395121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G037082P02AtanDown ^ 2) = (q11EdgeS003G037082P02AtanDown * q11EdgeS003G037082P02AtanDown) := pow_two q11EdgeS003G037082P02AtanDown
  have hBridge10 : (q11EdgeS003G037082P02AtanDown ^ 2) = N3.frac (1421320347832597395121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2871282476947114762433545113680418325713977024639621377457356561 : Int) * (1421320347832597395121 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (4081012208860114965753609389095221030328702966665863609372498797621947649947098738881 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G037082P02AtanP3 * (q11EdgeS003G037082P02AtanDown ^ 2)) = N3.frac (4081012208860114965753609389095221030328702966665863609372498797621947649947098738881) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4081012208860114965753609389095221030328702966665863609372498797621947649947098738881 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (4081012208860114965753609389095221030328702966665863609372498797621947649947098738881 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G037082P02AtanP3 * (q11EdgeS003G037082P02AtanDown ^ 2)) = q11EdgeS003G037082P02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G037082P02AtanDown ^ 2) 3 q11EdgeS003G037082P02AtanP3 q11EdgeS003G037082P02AtanP4 q11EdgeS003G037082P02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_c24806841c861e01 : q11EdgeS003G037082P02AtanP5 = N3.frac (5800425692206135212138743330570320870932898797522870526772535378848518988913383073874187275150704762399601) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G037082P02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G037082P02AtanP5_exact : (q11EdgeS003G037082P02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G037082P02AtanP5 := by
  have hBridge1 : q11EdgeS003G037082P02AtanP5 = N3.frac (5800425692206135212138743330570320870932898797522870526772535378848518988913383073874187275150704762399601) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_c24806841c861e01
  have hBridge2 : q11EdgeS003G037082P02AtanP4 = N3.frac (4081012208860114965753609389095221030328702966665863609372498797621947649947098738881) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_0b4a1aa82ab06c3c
  have hBridge3 : q11EdgeS003G037082P02AtanDown = N3.frac (37700402489) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (37700402489 : Int) * (37700402489 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1421320347832597395121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G037082P02AtanDown * q11EdgeS003G037082P02AtanDown) = N3.frac (1421320347832597395121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G037082P02AtanDown ^ 2) = (q11EdgeS003G037082P02AtanDown * q11EdgeS003G037082P02AtanDown) := pow_two q11EdgeS003G037082P02AtanDown
  have hBridge10 : (q11EdgeS003G037082P02AtanDown ^ 2) = N3.frac (1421320347832597395121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4081012208860114965753609389095221030328702966665863609372498797621947649947098738881 : Int) * (1421320347832597395121 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (5800425692206135212138743330570320870932898797522870526772535378848518988913383073874187275150704762399601 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G037082P02AtanP4 * (q11EdgeS003G037082P02AtanDown ^ 2)) = N3.frac (5800425692206135212138743330570320870932898797522870526772535378848518988913383073874187275150704762399601) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5800425692206135212138743330570320870932898797522870526772535378848518988913383073874187275150704762399601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (5800425692206135212138743330570320870932898797522870526772535378848518988913383073874187275150704762399601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G037082P02AtanP4 * (q11EdgeS003G037082P02AtanDown ^ 2)) = q11EdgeS003G037082P02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G037082P02AtanDown ^ 2) 4 q11EdgeS003G037082P02AtanP4 q11EdgeS003G037082P02AtanP5 q11EdgeS003G037082P02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_f99f83724f79d3f7 : q11EdgeS003G037082P02AtanP6 = N3.frac (8244263062423558617169708772151576604450950897062960661547467982748111517472550574120773917863444405159755123862784017889746721) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS003G037082P02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G037082P02AtanP6_exact : (q11EdgeS003G037082P02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G037082P02AtanP6 := by
  have hBridge1 : q11EdgeS003G037082P02AtanP6 = N3.frac (8244263062423558617169708772151576604450950897062960661547467982748111517472550574120773917863444405159755123862784017889746721) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_f99f83724f79d3f7
  have hBridge2 : q11EdgeS003G037082P02AtanP5 = N3.frac (5800425692206135212138743330570320870932898797522870526772535378848518988913383073874187275150704762399601) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_c24806841c861e01
  have hBridge3 : q11EdgeS003G037082P02AtanDown = N3.frac (37700402489) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (37700402489 : Int) * (37700402489 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1421320347832597395121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G037082P02AtanDown * q11EdgeS003G037082P02AtanDown) = N3.frac (1421320347832597395121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G037082P02AtanDown ^ 2) = (q11EdgeS003G037082P02AtanDown * q11EdgeS003G037082P02AtanDown) := pow_two q11EdgeS003G037082P02AtanDown
  have hBridge10 : (q11EdgeS003G037082P02AtanDown ^ 2) = N3.frac (1421320347832597395121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5800425692206135212138743330570320870932898797522870526772535378848518988913383073874187275150704762399601 : Int) * (1421320347832597395121 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (8244263062423558617169708772151576604450950897062960661547467982748111517472550574120773917863444405159755123862784017889746721 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G037082P02AtanP5 * (q11EdgeS003G037082P02AtanDown ^ 2)) = N3.frac (8244263062423558617169708772151576604450950897062960661547467982748111517472550574120773917863444405159755123862784017889746721) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8244263062423558617169708772151576604450950897062960661547467982748111517472550574120773917863444405159755123862784017889746721 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (8244263062423558617169708772151576604450950897062960661547467982748111517472550574120773917863444405159755123862784017889746721 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G037082P02AtanP5 * (q11EdgeS003G037082P02AtanDown ^ 2)) = q11EdgeS003G037082P02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G037082P02AtanDown ^ 2) 5 q11EdgeS003G037082P02AtanP5 q11EdgeS003G037082P02AtanP6 q11EdgeS003G037082P02AtanP5_exact hBridge19
def q11EdgeS003G037082P02AtanSeries : QI := ⟨((5299322925818994745685532098801806774426911098637798914486355024786919851961833859988893271071459321116134994923082987418464667961154426600623428636243861088351 : Rat) / (45045 * 2 ^ 520)), ((5299322925959613911288443376116838590867411521912411555073456058186251705864349542266151471147444478219195134481380588960606267933627431430960762157083862849441 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS003G037082P02AtanShifted : QI := ⟨((4117590263282139824429046388597232597532748704040840908949818648094702377284399525500024304423462278251062694920669727741024789604538762945247146771597084860613893671430628399 : Rat) / (4295825958251953125 * 2 ^ 520)), ((4117590263295550313121533732186597138686833877148868748425355256456355423517451711397495827019071234966734314199758017189867211357382835294854566116526516583410085564471598033 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS003G037082P02AtanPositive : QI := ⟨((19043782715164946616851434895678801318242598936783057809462427070216261730667249941211110120680816116519942511798095077220362004102349260112249205862088427560074834167674414127 : Rat) / (4295825958251953125 * 2 ^ 520)), ((19043782715178357105617647179234506714664056174837885250843762999059919703621439556946526816705949355897972581731593543048635271198456304161161720867572563047914617823347104721 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS003G037082P02AtanValue : QI := ⟨((1420066299255 : Rat) / 1099511627776), ((1420066299257 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_766c3e4c9b270bae : q11EdgeS003G037082P02AtanSeries.lo = N3.frac (5299322925818994745685532098801806774426911098637798914486355024786919851961833859988893271071459321116134994923082987418464667961154426600623428636243861088351) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G037082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_9bf2bc4af0126208 : q11EdgeS003G037082P02AtanSeries.hi = N3.frac (5299322925959613911288443376116838590867411521912411555073456058186251705864349542266151471147444478219195134481380588960606267933627431430960762157083862849441) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G037082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G037082P02AtanSeries_exact : atser q11EdgeS003G037082P02AtanRatio = q11EdgeS003G037082P02AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G037082P02AtanRatio q11EdgeS003G037082P02AtanDown q11EdgeS003G037082P02AtanUp q11EdgeS003G037082P02AtanH0 q11EdgeS003G037082P02AtanP6 q11EdgeS003G037082P02AtanSeries
    q11EdgeS003G037082P02AtanDown_exact q11EdgeS003G037082P02AtanUp_exact q11EdgeS003G037082P02AtanH0_exact q11EdgeS003G037082P02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G037082P02AtanDown = N3.frac (37700402489) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G037082P02AtanUp = N3.frac (18850201245) (549755813888) := rfl
  have hBridge6 : q11EdgeS003G037082P02AtanH0 = N3.frac (8943991809298321948929356930832866809981677540551840722549359414324613634418890659153540933041072634138573453649248511069173) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_f87ddfc6debcdb6d
  have hBridge7 : q11EdgeS003G037082P02AtanP6 = N3.frac (8244263062423558617169708772151576604450950897062960661547467982748111517472550574120773917863444405159755123862784017889746721) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_f99f83724f79d3f7
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (37700402489 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 37700402489 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS003G037082P02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (37700402489 : Int) * (8943991809298321948929356930832866809981677540551840722549359414324613634418890659153540933041072634138573453649248511069173 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (337192091068866070146939658920340812726038725994216014409931428089159246117009281474971005225185037075307661002867454699691793820371597 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G037082P02AtanDown * q11EdgeS003G037082P02AtanH0) = N3.frac (337192091068866070146939658920340812726038725994216014409931428089159246117009281474971005225185037075307661002867454699691793820371597) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (37700402489 : Int) * (8244263062423558617169708772151576604450950897062960661547467982748111517472550574120773917863444405159755123862784017889746721 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (310812035678563891662982286729028432503716797678049224914313248528444712513371712653761203999625281014397956514307005882520027807967988569 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS003G037082P02AtanDown * q11EdgeS003G037082P02AtanP6) = N3.frac (310812035678563891662982286729028432503716797678049224914313248528444712513371712653761203999625281014397956514307005882520027807967988569) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (310812035678563891662982286729028432503716797678049224914313248528444712513371712653761203999625281014397956514307005882520027807967988569 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (310812035678563891662982286729028432503716797678049224914313248528444712513371712653761203999625281014397956514307005882520027807967988569 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS003G037082P02AtanDown * q11EdgeS003G037082P02AtanP6) / (13 : Rat)) = N3.frac (310812035678563891662982286729028432503716797678049224914313248528444712513371712653761203999625281014397956514307005882520027807967988569) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((337192091068866070146939658920340812726038725994216014409931428089159246117009281474971005225185037075307661002867454699691793820371597 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (310812035678563891662982286729028432503716797678049224914313248528444712513371712653761203999625281014397956514307005882520027807967988569 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (5299322925818994745685532098801806774426911098637798914486355024786919851961833859988893271071459321116134994923082987418464667961154426600623428636243861088351 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS003G037082P02AtanDown * q11EdgeS003G037082P02AtanH0) - ((q11EdgeS003G037082P02AtanDown * q11EdgeS003G037082P02AtanP6) / (13 : Rat))) = N3.frac (5299322925818994745685532098801806774426911098637798914486355024786919851961833859988893271071459321116134994923082987418464667961154426600623428636243861088351) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((337192091068866070146939658920340812726038725994216014409931428089159246117009281474971005225185037075307661002867454699691793820371597 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (310812035678563891662982286729028432503716797678049224914313248528444712513371712653761203999625281014397956514307005882520027807967988569 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (5299322925818994747839459506054254543651378345669965951737112432695800980618024672291015128789125289806700138640486184848242506605301977366487221345462021871521 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS003G037082P02AtanDown * q11EdgeS003G037082P02AtanH0) + ((q11EdgeS003G037082P02AtanDown * q11EdgeS003G037082P02AtanP6) / (13 : Rat))) = N3.frac (5299322925818994747839459506054254543651378345669965951737112432695800980618024672291015128789125289806700138640486184848242506605301977366487221345462021871521) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((18850201245 : Int) * 1099511627776 - (37700402489 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS003G037082P02AtanUp - q11EdgeS003G037082P02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((5299322925818994747839459506054254543651378345669965951737112432695800980618024672291015128789125289806700138640486184848242506605301977366487221345462021871521 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (5299322925959613911288443376116838590867411521912411555073456058186251705864349542266151471147444478219195134481380588960606267933627431430960762157083862849441 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS003G037082P02AtanDown * q11EdgeS003G037082P02AtanH0) + ((q11EdgeS003G037082P02AtanDown * q11EdgeS003G037082P02AtanP6) / (13 : Rat))) + (q11EdgeS003G037082P02AtanUp - q11EdgeS003G037082P02AtanDown)) = N3.frac (5299322925959613911288443376116838590867411521912411555073456058186251705864349542266151471147444478219195134481380588960606267933627431430960762157083862849441) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS003G037082P02AtanSeries.lo = N3.frac (5299322925818994745685532098801806774426911098637798914486355024786919851961833859988893271071459321116134994923082987418464667961154426600623428636243861088351) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_766c3e4c9b270bae
  have hBridge52 : q11EdgeS003G037082P02AtanSeries.hi = N3.frac (5299322925959613911288443376116838590867411521912411555073456058186251705864349542266151471147444478219195134481380588960606267933627431430960762157083862849441) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9bf2bc4af0126208
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (5299322925818994745685532098801806774426911098637798914486355024786919851961833859988893271071459321116134994923082987418464667961154426600623428636243861088351 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (5299322925818994745685532098801806774426911098637798914486355024786919851961833859988893271071459321116134994923082987418464667961154426600623428636243861088351 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS003G037082P02AtanDown * q11EdgeS003G037082P02AtanH0) - ((q11EdgeS003G037082P02AtanDown * q11EdgeS003G037082P02AtanP6) / (13 : Rat))) = q11EdgeS003G037082P02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (5299322925959613911288443376116838590867411521912411555073456058186251705864349542266151471147444478219195134481380588960606267933627431430960762157083862849441 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (5299322925959613911288443376116838590867411521912411555073456058186251705864349542266151471147444478219195134481380588960606267933627431430960762157083862849441 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS003G037082P02AtanDown * q11EdgeS003G037082P02AtanH0) + ((q11EdgeS003G037082P02AtanDown * q11EdgeS003G037082P02AtanP6) / (13 : Rat))) + (q11EdgeS003G037082P02AtanUp - q11EdgeS003G037082P02AtanDown)) = q11EdgeS003G037082P02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_277b6915623613fd : q11EdgeS003G037082P02AtanShifted.lo = N3.frac (4117590263282139824429046388597232597532748704040840908949818648094702377284399525500024304423462278251062694920669727741024789604538762945247146771597084860613893671430628399) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G037082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_bd30592dc3cc80c6 : q11EdgeS003G037082P02AtanShifted.hi = N3.frac (4117590263295550313121533732186597138686833877148868748425355256456355423517451711397495827019071234966734314199758017189867211357382835294854566116526516583410085564471598033) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G037082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G037082P02AtanShifted_exact : atanS q11EdgeS003G037082P02AtanReduced = q11EdgeS003G037082P02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G037082P02AtanReduced q11EdgeS003G037082P02AtanRatio q11EdgeS003G037082P02AtanIndex q11EdgeS003G037082P02AtanSeries q11EdgeS003G037082P02AtanShifted
    q11EdgeS003G037082P02AtanIndex_exact q11EdgeS003G037082P02AtanRatio_exact q11EdgeS003G037082P02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G037082P02AtanSeries.lo = N3.frac (5299322925818994745685532098801806774426911098637798914486355024786919851961833859988893271071459321116134994923082987418464667961154426600623428636243861088351) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_766c3e4c9b270bae
  have hBridge9 : q11EdgeS003G037082P02AtanSeries.hi = N3.frac (5299322925959613911288443376116838590867411521912411555073456058186251705864349542266151471147444478219195134481380588960606267933627431430960762157083862849441) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9bf2bc4af0126208
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (5299322925818994745685532098801806774426911098637798914486355024786919851961833859988893271071459321116134994923082987418464667961154426600623428636243861088351 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (4117590263282139824429046388597232597532748704040840908949818648094702377284399525500024304423462278251062694920669727741024789604538762945247146771597084860613893671430628399 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS003G037082P02AtanSeries.lo) = N3.frac (4117590263282139824429046388597232597532748704040840908949818648094702377284399525500024304423462278251062694920669727741024789604538762945247146771597084860613893671430628399) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (5299322925959613911288443376116838590867411521912411555073456058186251705864349542266151471147444478219195134481380588960606267933627431430960762157083862849441 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (4117590263295550313121533732186597138686833877148868748425355256456355423517451711397495827019071234966734314199758017189867211357382835294854566116526516583410085564471598033 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS003G037082P02AtanSeries.hi) = N3.frac (4117590263295550313121533732186597138686833877148868748425355256456355423517451711397495827019071234966734314199758017189867211357382835294854566116526516583410085564471598033) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G037082P02AtanShifted.lo = N3.frac (4117590263282139824429046388597232597532748704040840908949818648094702377284399525500024304423462278251062694920669727741024789604538762945247146771597084860613893671430628399) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_277b6915623613fd
  have hBridge21 : q11EdgeS003G037082P02AtanShifted.hi = N3.frac (4117590263295550313121533732186597138686833877148868748425355256456355423517451711397495827019071234966734314199758017189867211357382835294854566116526516583410085564471598033) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bd30592dc3cc80c6
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (4117590263282139824429046388597232597532748704040840908949818648094702377284399525500024304423462278251062694920669727741024789604538762945247146771597084860613893671430628399 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (4117590263282139824429046388597232597532748704040840908949818648094702377284399525500024304423462278251062694920669727741024789604538762945247146771597084860613893671430628399 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS003G037082P02AtanSeries.lo) = q11EdgeS003G037082P02AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (4117590263295550313121533732186597138686833877148868748425355256456355423517451711397495827019071234966734314199758017189867211357382835294854566116526516583410085564471598033 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (4117590263295550313121533732186597138686833877148868748425355256456355423517451711397495827019071234966734314199758017189867211357382835294854566116526516583410085564471598033 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS003G037082P02AtanSeries.hi) = q11EdgeS003G037082P02AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G037082P02AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_a1b2bc43eb93896e : q11EdgeS003G037082P02AtanPositive.lo = N3.frac (19043782715164946616851434895678801318242598936783057809462427070216261730667249941211110120680816116519942511798095077220362004102349260112249205862088427560074834167674414127) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G037082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_426043cb241802de : q11EdgeS003G037082P02AtanPositive.hi = N3.frac (19043782715178357105617647179234506714664056174837885250843762999059919703621439556946526816705949355897972581731593543048635271198456304161161720867572563047914617823347104721) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G037082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G037082P02AtanPositive_exact : atanP q11EdgeS003G037082P02AtanMagnitude = q11EdgeS003G037082P02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G037082P02AtanMagnitude q11EdgeS003G037082P02AtanReduced q11EdgeS003G037082P02AtanShifted q11EdgeS003G037082P02AtanPositive
    q11EdgeS003G037082P02AtanReduced_exact q11EdgeS003G037082P02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G037082P02AtanMagnitude = N3.frac (9353614060086388859501) (2682114490150000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (2682114490150000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2682114490149999999999 rfl
  have hInt7 : (1 : Int) * 2682114490150000000000 < (9353614060086388859501 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6671499569936388859500 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G037082P02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G037082P02AtanShifted.lo = N3.frac (4117590263282139824429046388597232597532748704040840908949818648094702377284399525500024304423462278251062694920669727741024789604538762945247146771597084860613893671430628399) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_277b6915623613fd
  have hBridge24 : q11EdgeS003G037082P02AtanShifted.hi = N3.frac (4117590263295550313121533732186597138686833877148868748425355256456355423517451711397495827019071234966734314199758017189867211357382835294854566116526516583410085564471598033) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bd30592dc3cc80c6
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (4117590263295550313121533732186597138686833877148868748425355256456355423517451711397495827019071234966734314199758017189867211357382835294854566116526516583410085564471598033 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (19043782715164946616851434895678801318242598936783057809462427070216261730667249941211110120680816116519942511798095077220362004102349260112249205862088427560074834167674414127 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G037082P02AtanShifted.hi) = N3.frac (19043782715164946616851434895678801318242598936783057809462427070216261730667249941211110120680816116519942511798095077220362004102349260112249205862088427560074834167674414127) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (4117590263282139824429046388597232597532748704040840908949818648094702377284399525500024304423462278251062694920669727741024789604538762945247146771597084860613893671430628399 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (19043782715178357105617647179234506714664056174837885250843762999059919703621439556946526816705949355897972581731593543048635271198456304161161720867572563047914617823347104721 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G037082P02AtanShifted.lo) = N3.frac (19043782715178357105617647179234506714664056174837885250843762999059919703621439556946526816705949355897972581731593543048635271198456304161161720867572563047914617823347104721) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G037082P02AtanPositive.lo = N3.frac (19043782715164946616851434895678801318242598936783057809462427070216261730667249941211110120680816116519942511798095077220362004102349260112249205862088427560074834167674414127) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a1b2bc43eb93896e
  have hBridge46 : q11EdgeS003G037082P02AtanPositive.hi = N3.frac (19043782715178357105617647179234506714664056174837885250843762999059919703621439556946526816705949355897972581731593543048635271198456304161161720867572563047914617823347104721) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_426043cb241802de
  have hInt47 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (19043782715164946616851434895678801318242598936783057809462427070216261730667249941211110120680816116519942511798095077220362004102349260112249205862088427560074834167674414127 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (19043782715164946616851434895678801318242598936783057809462427070216261730667249941211110120680816116519942511798095077220362004102349260112249205862088427560074834167674414127 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G037082P02AtanShifted.hi) = q11EdgeS003G037082P02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (19043782715178357105617647179234506714664056174837885250843762999059919703621439556946526816705949355897972581731593543048635271198456304161161720867572563047914617823347104721 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (19043782715178357105617647179234506714664056174837885250843762999059919703621439556946526816705949355897972581731593543048635271198456304161161720867572563047914617823347104721 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G037082P02AtanShifted.lo) = q11EdgeS003G037082P02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G037082P02AtanValue_exact : atanI q11EdgeS003G037082P02AtanArgument = q11EdgeS003G037082P02AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G037082P02AtanArgument q11EdgeS003G037082P02AtanMagnitude q11EdgeS003G037082P02AtanPositive q11EdgeS003G037082P02AtanValue
    q11EdgeS003G037082P02AtanMagnitude_exact q11EdgeS003G037082P02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G037082P02AtanArgument = N3.frac (9353614060086388859501) (2682114490150000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (2682114490150000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2682114490149999999999 rfl
  have hInt7 : (0 : Int) * 2682114490150000000000 ≤ (9353614060086388859501 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9353614060086388859501 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G037082P02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G037082P02AtanPositive.lo = N3.frac (19043782715164946616851434895678801318242598936783057809462427070216261730667249941211110120680816116519942511798095077220362004102349260112249205862088427560074834167674414127) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a1b2bc43eb93896e
  have hBridge10 : q11EdgeS003G037082P02AtanPositive.hi = N3.frac (19043782715178357105617647179234506714664056174837885250843762999059919703621439556946526816705949355897972581731593543048635271198456304161161720867572563047914617823347104721) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_426043cb241802de
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1420066299255 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) ≤ (19043782715164946616851434895678801318242598936783057809462427070216261730667249941211110120680816116519942511798095077220362004102349260112249205862088427560074834167674414127 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 3722894340741010475243758982277328732174990748123768638565222700861954375683251428993506420941825552325929549375474613020053470034675191302091725626963984072957197164899991552 rfl
  have hInt13 : (19043782715164946616851434895678801318242598936783057809462427070216261730667249941211110120680816116519942511798095077220362004102349260112249205862088427560074834167674414127 : Int) * 1099511627776 < ((1420066299255 : Int)+1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 11022093652527160578230654007082591648984873348277216705662263266727080310221605103478183709940209723560239519277119726840965662076265561706626626899380207927042802835100008447 rfl
  have hBridge14 : (rdn q11EdgeS003G037082P02AtanPositive.lo) = N3.frac (1420066299255) 1099511627776 := root129_rdn_cert (1420066299255 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1420066299257 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (19043782715178357105617647179234506714664056174837885250843762999059919703621439556946526816705949355897972581731593543048635271198456304161161720867572563047914617823347104721 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 3722894680082669224069063584181221498655578659708672362701023990334527565982349676763853325881494281295774713966332261345310972883267574591260750279468173213317128443444330495 rfl
  have hInt17 : (19043782715178357105617647179234506714664056174837885250843762999059919703621439556946526816705949355897972581731593543048635271198456304161161720867572563047914617823347104721 : Int) * 1099511627776 ≤ (1420066299257 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 11022093313185501829405349405178698882504285436692312981526461977254507119922506855707836805000540994590394354686262078515708159227673178417457602246876018786682871556555669504 rfl
  have hBridge18 : (rup q11EdgeS003G037082P02AtanPositive.hi) = N3.frac (1420066299257) 1099511627776 := root129_rup_cert (1420066299257 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G037082P02AtanValue.lo = N3.frac (1420066299255) (1099511627776) := rfl
  have hBridge20 : q11EdgeS003G037082P02AtanValue.hi = N3.frac (1420066299257) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1420066299255 : Int) * 1099511627776 = (1420066299255 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G037082P02AtanPositive.lo) = q11EdgeS003G037082P02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1420066299257 : Int) * 1099511627776 = (1420066299257 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G037082P02AtanPositive.hi) = q11EdgeS003G037082P02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G037082P02 : EV := ⟨⟨((-33615502897 : Rat) / 1099511627776), ((-16807751447 : Rat) / 549755813888)⟩, ⟨((84169697267 : Rat) / 137438953472), ((673357578137 : Rat) / 1099511627776)⟩, ⟨((1420066299255 : Rat) / 1099511627776), ((1420066299257 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS003G037082P02AtU_exact : edge q11EdgeS003G037082P02U q11EdgeS003G037082Y = q11EdgeS003G037082P02 := by
  refine q11Edge082_exact q11EdgeS003G037082P02U q11EdgeS003G037082Y q11EdgeS003G037082P02LogArgument q11EdgeS003G037082P02AtanArgument q11EdgeS003G037082P02LogValue q11EdgeS003G037082P02AtanValue q11EdgeS003G037082P02
    q11EdgeS003G037082P02LogArgument_exact q11EdgeS003G037082P02AtanArgument_exact q11EdgeS003G037082P02LogValue_exact q11EdgeS003G037082P02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G037082P02U = N3.frac (9353614060086388859501) (5274355490485406245000) := rfl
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
  have hInt18 : (0 : Int) * 5274355490485406245000 ≤ (9353614060086388859501 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9353614060086388859501 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G037082P02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1054871098097081249 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1054871098097081248 rfl
  have hInt22 : (0 : Int) * 1054871098097081249 ≤ (536422898030000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 536422898030000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G037082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G037082P02LogValue.lo = N3.frac (84169697267) (68719476736) := rfl
  have hBridge25 : q11EdgeS003G037082P02LogValue.hi = N3.frac (673357578137) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (84169697267 : Int) * (137438953472 : Int) = (84169697267 : Int) * 2 * 68719476736 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G037082P02LogValue.lo) = N3.frac (84169697267) (137438953472) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (673357578137 : Int) * (1099511627776 : Int) = (673357578137 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G037082P02LogValue.hi) = N3.frac (673357578137) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G037082P02AtanValue.lo = N3.frac (1420066299255) (1099511627776) := rfl
  have hBridge37 : q11EdgeS003G037082P02AtanValue.hi = N3.frac (1420066299257) (1099511627776) := rfl
  have hInt38 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((84169697267 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (-53269256205 : Int) * 137438953472 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G037082P02LogValue.lo) - (1 : Rat)) = N3.frac (-53269256205) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5274355490485406245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (144980379770322297520314646528000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (9353614060086388859501 : Int) * (-53269256205 : Int) * (144980379770322297520314646528000 : Int) = (-99652012761886422518003303490741 : Int) * 5274355490485406245000 * 137438953472 := rfl
  have hBridge47 : (q11EdgeS003G037082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G037082P02LogValue.lo) - (1 : Rat))) = N3.frac (-99652012761886422518003303490741) (144980379770322297520314646528000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1054871098097081249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (9061273735645143595019665408 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (536422898030000000 : Int) * (1420066299255 : Int) * (9061273735645143595019665408 : Int) = (5951219372196127577872265625 : Int) * 1054871098097081249 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS003G037082Y * q11EdgeS003G037082P02AtanValue.lo) = N3.frac (5951219372196127577872265625) (9061273735645143595019665408) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (144980379770322297520314646528000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (9061273735645143595019665408 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (144980379770322297520314646528000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-99652012761886422518003303490741 : Int) * 9061273735645143595019665408 + (5951219372196127577872265625 : Int) * 144980379770322297520314646528000) * (144980379770322297520314646528000 : Int) = (-4432502806748381272047053490741 : Int) * 144980379770322297520314646528000 * 9061273735645143595019665408 := rfl
  have hBridge57 : ((q11EdgeS003G037082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G037082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS003G037082Y * q11EdgeS003G037082P02AtanValue.lo)) = N3.frac (-4432502806748381272047053490741) (144980379770322297520314646528000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((673357578137 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-426154049639 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G037082P02LogValue.hi) - (1 : Rat)) = N3.frac (-426154049639) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5274355490485406245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (5799215190812891900812585861120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (9353614060086388859501 : Int) * (-426154049639 : Int) * (5799215190812891900812585861120000 : Int) = (-3986080510466103286660045750770139 : Int) * 5274355490485406245000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS003G037082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G037082P02LogValue.hi) - (1 : Rat))) = N3.frac (-3986080510466103286660045750770139) (5799215190812891900812585861120000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1054871098097081249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (9061273735645143595019665408 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (536422898030000000 : Int) * (1420066299257 : Int) * (9061273735645143595019665408 : Int) = (5951219372204509185653984375 : Int) * 1054871098097081249 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS003G037082Y * q11EdgeS003G037082P02AtanValue.hi) = N3.frac (5951219372204509185653984375) (9061273735645143595019665408) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (5799215190812891900812585861120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (9061273735645143595019665408 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (5799215190812891900812585861120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-3986080510466103286660045750770139 : Int) * 9061273735645143595019665408 + (5951219372204509185653984375 : Int) * 5799215190812891900812585861120000) * (5799215190812891900812585861120000 : Int) = (-177300112255217407841495750770139 : Int) * 5799215190812891900812585861120000 * 9061273735645143595019665408 := rfl
  have hBridge77 : ((q11EdgeS003G037082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G037082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS003G037082Y * q11EdgeS003G037082P02AtanValue.hi)) = N3.frac (-177300112255217407841495750770139) (5799215190812891900812585861120000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (144980379770322297520314646528000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-33615502897 : Int) * 144980379770322297520314646528000 ≤ (-4432502806748381272047053490741 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7827936836303645444335137193984 rfl
  have hInt80 : (-4432502806748381272047053490741 : Int) * 1099511627776 < ((-33615502897 : Int)+1) * 144980379770322297520314646528000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137152442934018652075979509334015 rfl
  have hBridge81 : (rdn ((q11EdgeS003G037082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G037082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS003G037082Y * q11EdgeS003G037082P02AtanValue.lo))) = N3.frac (-33615502897) 1099511627776 := root129_rdn_cert (-33615502897 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (5799215190812891900812585861120000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-33615502894 : Int)-1) * 5799215190812891900812585861120000 < (-177300112255217407841495750770139 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4897126650513273339052690438619135 rfl
  have hInt84 : (-177300112255217407841495750770139 : Int) * 1099511627776 ≤ (-33615502894 : Int) * 5799215190812891900812585861120000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 902088540299618561759895422500864 rfl
  have hBridge85 : (rup ((q11EdgeS003G037082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G037082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS003G037082Y * q11EdgeS003G037082P02AtanValue.hi))) = N3.frac (-33615502894) 1099511627776 := root129_rup_cert (-33615502894 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G037082P02.g.lo = N3.frac (-33615502897) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-33615502897 : Int) * 1099511627776 = (-33615502897 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G037082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G037082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS003G037082Y * q11EdgeS003G037082P02AtanValue.lo))) = q11EdgeS003G037082P02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G037082P02.g.hi = N3.frac (-16807751447) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-33615502894 : Int) * 549755813888 = (-16807751447 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G037082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G037082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS003G037082Y * q11EdgeS003G037082P02AtanValue.hi))) = q11EdgeS003G037082P02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G037082P02.l.lo = N3.frac (84169697267) (137438953472) := rfl
  have hInt97 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (84169697267 : Int) * 137438953472 = (84169697267 : Int) * 137438953472 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G037082P02LogValue.lo) = q11EdgeS003G037082P02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G037082P02.l.hi = N3.frac (673357578137) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (673357578137 : Int) * 1099511627776 = (673357578137 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G037082P02LogValue.hi) = q11EdgeS003G037082P02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G037082P02.a.lo = N3.frac (1420066299255) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1420066299255 : Int) * 1099511627776 = (1420066299255 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS003G037082P02AtanValue.lo = q11EdgeS003G037082P02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G037082P02.a.hi = N3.frac (1420066299257) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1420066299257 : Int) * 1099511627776 = (1420066299257 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS003G037082P02AtanValue.hi = q11EdgeS003G037082P02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G037082P02_exact : edge (q11EdgeS003G037082X - pinnedEdge 2) q11EdgeS003G037082Y = q11EdgeS003G037082P02 := by
  rw [q11EdgeS003G037082P02U_exact]
  exact q11EdgeS003G037082P02AtU_exact

end Li2Lean.P0.Q11Data
end
