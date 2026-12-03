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
def q11EdgeS003G037082F01U : Rat := ((19902325041057201349501 : Rat) / 5274355490485406245000)
def q11EdgeS003G037082F01LogArgument : Rat := ((403296280178165125829131262303466735552949001 : Rat) / 27818825840013550286627689322685000025000000)
def q11EdgeS003G037082F01AtanArgument : Rat := ((19902325041057201349501 : Rat) / 2682114490150000000000)
theorem q11EdgeS003G037082F01U_exact : q11EdgeS003G037082X + frequencyEdge 1 = q11EdgeS003G037082F01U := by
  have hBridge1 : q11EdgeS003G037082X = N3.frac (11990791805329091982001) (5274355490485406245000) := rfl
  have hBridge2 : frequencyEdge 1 = N3.frac (3) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5274355490485406245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5274355490485406245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((11990791805329091982001 : Int) * 2 + (3 : Int) * 5274355490485406245000) * (5274355490485406245000 : Int) = (19902325041057201349501 : Int) * 5274355490485406245000 * 2 := rfl
  have hBridge7 : (q11EdgeS003G037082X + frequencyEdge 1) = N3.frac (19902325041057201349501) (5274355490485406245000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G037082F01U = N3.frac (19902325041057201349501) (5274355490485406245000) := rfl
  have hInt9 : (5274355490485406245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5274355490485406245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (19902325041057201349501 : Int) * 5274355490485406245000 = (19902325041057201349501 : Int) * 5274355490485406245000 := rfl
  have hBridge12 : (q11EdgeS003G037082X + frequencyEdge 1) = q11EdgeS003G037082F01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G037082F01LogArgument_exact : q11EdgeS003G037082F01U ^ 2 + q11EdgeS003G037082Y ^ 2 = q11EdgeS003G037082F01LogArgument := by
  have hBridge1 : q11EdgeS003G037082F01U = N3.frac (19902325041057201349501) (5274355490485406245000) := rfl
  have hInt2 : (5274355490485406245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5274355490485406245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (27818825840013550286627689322685000025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (19902325041057201349501 : Int) * (19902325041057201349501 : Int) * (27818825840013550286627689322685000025000000 : Int) = (396102542039892531382108762303466735552949001 : Int) * 5274355490485406245000 * 5274355490485406245000 := rfl
  have hBridge6 : (q11EdgeS003G037082F01U * q11EdgeS003G037082F01U) = N3.frac (396102542039892531382108762303466735552949001) (27818825840013550286627689322685000025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G037082F01U ^ 2) = (q11EdgeS003G037082F01U * q11EdgeS003G037082F01U) := pow_two q11EdgeS003G037082F01U
  have hBridge8 : (q11EdgeS003G037082F01U ^ 2) = N3.frac (396102542039892531382108762303466735552949001) (27818825840013550286627689322685000025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((396102542039892531382108762303466735552949001 : Int) * 1112753033600542011465107572907400001 + (287749525530903777880900000000000000 : Int) * 27818825840013550286627689322685000025000000) * (27818825840013550286627689322685000025000000 : Int) = (403296280178165125829131262303466735552949001 : Int) * 27818825840013550286627689322685000025000000 * 1112753033600542011465107572907400001 := rfl
  have hBridge21 : ((q11EdgeS003G037082F01U ^ 2) + (q11EdgeS003G037082Y ^ 2)) = N3.frac (403296280178165125829131262303466735552949001) (27818825840013550286627689322685000025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G037082F01LogArgument = N3.frac (403296280178165125829131262303466735552949001) (27818825840013550286627689322685000025000000) := rfl
  have hInt23 : (27818825840013550286627689322685000025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (27818825840013550286627689322685000025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (403296280178165125829131262303466735552949001 : Int) * 27818825840013550286627689322685000025000000 = (403296280178165125829131262303466735552949001 : Int) * 27818825840013550286627689322685000025000000 := rfl
  have hBridge26 : ((q11EdgeS003G037082F01U ^ 2) + (q11EdgeS003G037082Y ^ 2)) = q11EdgeS003G037082F01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G037082F01AtanArgument_exact : q11EdgeS003G037082F01U / q11EdgeS003G037082Y = q11EdgeS003G037082F01AtanArgument := by
  have hBridge1 : q11EdgeS003G037082F01U = N3.frac (19902325041057201349501) (5274355490485406245000) := rfl
  have hBridge2 : q11EdgeS003G037082Y = N3.frac (536422898030000000) (1054871098097081249) := rfl
  have hInt3 : (5274355490485406245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1054871098097081249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2682114490150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (536422898030000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (19902325041057201349501 : Int) * 1054871098097081249 * (2682114490150000000000 : Int) = (19902325041057201349501 : Int) * 5274355490485406245000 * (536422898030000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G037082F01U / q11EdgeS003G037082Y) = N3.frac (19902325041057201349501) (2682114490150000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G037082F01AtanArgument = N3.frac (19902325041057201349501) (2682114490150000000000) := rfl
  have hInt10 : (2682114490150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2682114490150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (19902325041057201349501 : Int) * 2682114490150000000000 = (19902325041057201349501 : Int) * 2682114490150000000000 := rfl
  have hBridge13 : (q11EdgeS003G037082F01U / q11EdgeS003G037082Y) = q11EdgeS003G037082F01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G037082F01LogK : Int := 4
def q11EdgeS003G037082F01LogDown : Rat := ((996242958017 : Rat) / 1099511627776)
def q11EdgeS003G037082F01LogUp : Rat := ((498121479009 : Rat) / 549755813888)
def q11EdgeS003G037082F01LogY : Rat := ((-103268669759 : Rat) / 2095754585793)
theorem q11EdgeS003G037082F01LogK_exact : logRed q11EdgeS003G037082F01LogArgument = q11EdgeS003G037082F01LogK := by
  have hBridge1 : q11EdgeS003G037082F01LogArgument = N3.frac (403296280178165125829131262303466735552949001) (27818825840013550286627689322685000025000000) := rfl
  have hInt2 : (27818825840013550286627689322685000025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (10333328433343227764037758134546506873051001 : Int) * 403296280178165125829131262303466735552949001 + (-149804774040188627291217149259588207049596793 : Int) * 27818825840013550286627689322685000025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G037082F01LogArgument.num = (403296280178165125829131262303466735552949001 : Int) ∧ q11EdgeS003G037082F01LogArgument.den = (27818825840013550286627689322685000025000000 : Nat) := N3.canonical hInt2 (10333328433343227764037758134546506873051001) (-149804774040188627291217149259588207049596793) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 148 ≤ 403296280178165125829131262303466735552949001 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (403296280178165125829131262303466735552949001 : Nat) < 2 ^ (148 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 403296280178165125829131262303466735552949001 = 148 := N3.log2 hInt5 hInt6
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
  have hInt21 : (403296280178165125829131262303466735552949001 : Int) * 1 * (445101213440216804586043029162960000400000000 : Int) = (403296280178165125829131262303466735552949001 : Int) * 27818825840013550286627689322685000025000000 * (16 : Int) := rfl
  have hBridge22 : (q11EdgeS003G037082F01LogArgument / pow2z (4 : Int)) = N3.frac (403296280178165125829131262303466735552949001) (445101213440216804586043029162960000400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (445101213440216804586043029162960000400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 445101213440216804586043029162960000399999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (403296280178165125829131262303466735552949001 : Int) * 3 ≤ (4 : Int) * 445101213440216804586043029162960000400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 570516013226371840856778329741439794941152997 rfl
  have hBridge42 : (q11EdgeS003G037082F01LogArgument / pow2z (4 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (445101213440216804586043029162960000400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 445101213440216804586043029162960000399999999 rfl
  have hInt45 : (2 : Int) * 445101213440216804586043029162960000400000000 ≤ (403296280178165125829131262303466735552949001 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 319686413654061768315307728584480205858847003 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G037082F01LogArgument / pow2z (4 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (148 : Int) - 144 = 4 := rfl
  have he : (Nat.log2 q11EdgeS003G037082F01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G037082F01LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 403296280178165125829131262303466735552949001 : Int) - (Nat.log2 27818825840013550286627689322685000025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G037082F01LogArgument (4) he hBridge42 hBridge46
theorem q11EdgeS003G037082F01LogDown_exact : rdn (q11EdgeS003G037082F01LogArgument / pow2z q11EdgeS003G037082F01LogK) = q11EdgeS003G037082F01LogDown := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G037082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS003G037082F01LogK]
  have hBridge8 : pow2z q11EdgeS003G037082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G037082F01LogArgument = N3.frac (403296280178165125829131262303466735552949001) (27818825840013550286627689322685000025000000) := rfl
  have hInt10 : (27818825840013550286627689322685000025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (445101213440216804586043029162960000400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (403296280178165125829131262303466735552949001 : Int) * 1 * (445101213440216804586043029162960000400000000 : Int) = (403296280178165125829131262303466735552949001 : Int) * 27818825840013550286627689322685000025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS003G037082F01LogArgument / pow2z q11EdgeS003G037082F01LogK) = N3.frac (403296280178165125829131262303466735552949001) (445101213440216804586043029162960000400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (445101213440216804586043029162960000400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (996242958017 : Int) * 445101213440216804586043029162960000400000000 ≤ (403296280178165125829131262303466735552949001 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 62434602712817288704071365744384319823051776 rfl
  have hInt18 : (403296280178165125829131262303466735552949001 : Int) * 1099511627776 < ((996242958017 : Int)+1) * 445101213440216804586043029162960000400000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 382666610727399515881971663418575680576948223 rfl
  have hBridge19 : (rdn (q11EdgeS003G037082F01LogArgument / pow2z q11EdgeS003G037082F01LogK)) = N3.frac (996242958017) 1099511627776 := root129_rdn_cert (996242958017 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G037082F01LogDown = N3.frac (996242958017) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (996242958017 : Int) * 1099511627776 = (996242958017 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G037082F01LogArgument / pow2z q11EdgeS003G037082F01LogK)) = q11EdgeS003G037082F01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G037082F01LogUp_exact : rup (q11EdgeS003G037082F01LogArgument / pow2z q11EdgeS003G037082F01LogK) = q11EdgeS003G037082F01LogUp := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G037082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS003G037082F01LogK]
  have hBridge8 : pow2z q11EdgeS003G037082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G037082F01LogArgument = N3.frac (403296280178165125829131262303466735552949001) (27818825840013550286627689322685000025000000) := rfl
  have hInt10 : (27818825840013550286627689322685000025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (445101213440216804586043029162960000400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (403296280178165125829131262303466735552949001 : Int) * 1 * (445101213440216804586043029162960000400000000 : Int) = (403296280178165125829131262303466735552949001 : Int) * 27818825840013550286627689322685000025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS003G037082F01LogArgument / pow2z q11EdgeS003G037082F01LogK) = N3.frac (403296280178165125829131262303466735552949001) (445101213440216804586043029162960000400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (445101213440216804586043029162960000400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((996242958018 : Int)-1) * 445101213440216804586043029162960000400000000 < (403296280178165125829131262303466735552949001 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 62434602712817288704071365744384319823051775 rfl
  have hInt18 : (403296280178165125829131262303466735552949001 : Int) * 1099511627776 ≤ (996242958018 : Int) * 445101213440216804586043029162960000400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 382666610727399515881971663418575680576948224 rfl
  have hBridge19 : (rup (q11EdgeS003G037082F01LogArgument / pow2z q11EdgeS003G037082F01LogK)) = N3.frac (996242958018) 1099511627776 := root129_rup_cert (996242958018 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G037082F01LogUp = N3.frac (498121479009) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (996242958018 : Int) * 549755813888 = (498121479009 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G037082F01LogArgument / pow2z q11EdgeS003G037082F01LogK)) = q11EdgeS003G037082F01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G037082F01LogY_exact : logCoordinate q11EdgeS003G037082F01LogDown = q11EdgeS003G037082F01LogY := by
  have hBridge1 : q11EdgeS003G037082F01LogDown = N3.frac (996242958017) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((996242958017 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-103268669759 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS003G037082F01LogDown - (1 : Rat)) = N3.frac (-103268669759) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((996242958017 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2095754585793 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS003G037082F01LogDown + (1 : Rat)) = N3.frac (2095754585793) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2095754585793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2095754585793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-103268669759 : Int) * 1099511627776 * (2095754585793 : Int) = (-103268669759 : Int) * 1099511627776 * (2095754585793 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G037082F01LogDown - (1 : Rat)) / (q11EdgeS003G037082F01LogDown + (1 : Rat))) = N3.frac (-103268669759) (2095754585793) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G037082F01LogDown = ((q11EdgeS003G037082F01LogDown - (1 : Rat)) / (q11EdgeS003G037082F01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G037082F01LogDown = N3.frac (-103268669759) (2095754585793) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G037082F01LogY = N3.frac (-103268669759) (2095754585793) := rfl
  have hInt23 : (2095754585793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2095754585793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-103268669759 : Int) * 2095754585793 = (-103268669759 : Int) * 2095754585793 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G037082F01LogDown = q11EdgeS003G037082F01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G037082F01LogH0 : Rat := ((209940192754669333066773132520927846919627450060051000542455899945599823234188028948696917163309875808224448383074965354817796 : Rat) / 209770168016291177405362580598168551649522469815301091260990605716556703488013627961960529144137512260628097334028632196886955)
def q11EdgeS003G037082F01LogH1 : Rat := ((15943180014718082347226200535593137083080685231987148508269863276734498219723252212789999257669055961 : Rat) / 47759841386213953313475986767734968138417440448239287930306488157957962265784655902414785981944298795)
def q11EdgeS003G037082F01LogH2 : Rat := ((2178542293170849140997961355500349098068242443486830771478989138329110928416 : Rat) / 10873817143814118838213169859560766223914587424005476065491090852976112502955)
def q11EdgeS003G037082F01LogH3 : Rat := ((70868646625248979731760607166337102261277813106365 : Rat) / 495143601172998054470042256041683614901758357416559)
def q11EdgeS003G037082F01LogH4 : Rat := ((1792964440221497021551484 : Rat) / 16104686707532092990609113)
def q11EdgeS003G037082F01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G037082F01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G037082F01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G037082F01LogP1 : Rat := ((10664418153793401118081 : Rat) / 4392187283872388997438849)
def q11EdgeS003G037082F01LogP2 : Rat := ((113729814558958253982176511182958180905122561 : Rat) / 19291309136610313810521126858766894087081494444801)
def q11EdgeS003G037082F01LogP3 : Rat := ((1212862299010111454566929994913809143302901830901439937477738125441 : Rat) / 84731042679071055882180544360213762783750031875367345964865643010203474049)
def q11EdgeS003G037082F01LogP4 : Rat := ((12934470719615032830749717558816851389829116480565415488965759940840895694244810431198721 : Rat) / 372154608204264571273838857930402349130525509986280165690699907724347757915205110927907423235929601)
def q11EdgeS003G037082F01LogP5 : Rat := ((137938604351971752822666788239681623512637157135487728451722805864549603381872901047662729095827269966497174401 : Rat) / 1634572737789281901859968160505209493372902362197151360475251473116026260945560737365926201123149446186712446758664666469249)
def q11EdgeS003G037082F01LogP6 : Rat := ((1471034956360093005064663767519900818238147985364404430913448525942849438678215716236130184890112299919565334688299990933880651444481 : Rat) / 7179349593482560775012272448475842623387754422511003263998856776817274680166797674100176989952536479055915218507846075592471908348507896668616454401)
theorem q11EdgeS003G037082F01LogH6_exact : hsum (q11EdgeS003G037082F01LogY ^ 2) 6 0 = q11EdgeS003G037082F01LogH6 := by
  have hBridge1 : q11EdgeS003G037082F01LogY = N3.frac (-103268669759) (2095754585793) := rfl
  have hInt2 : (2095754585793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2095754585793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4392187283872388997438849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-103268669759 : Int) * (-103268669759 : Int) * (4392187283872388997438849 : Int) = (10664418153793401118081 : Int) * 2095754585793 * 2095754585793 := rfl
  have hBridge6 : (q11EdgeS003G037082F01LogY * q11EdgeS003G037082F01LogY) = N3.frac (10664418153793401118081) (4392187283872388997438849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G037082F01LogY ^ 2) = (q11EdgeS003G037082F01LogY * q11EdgeS003G037082F01LogY) := pow_two q11EdgeS003G037082F01LogY
  have hBridge8 : (q11EdgeS003G037082F01LogY ^ 2) = N3.frac (10664418153793401118081) (4392187283872388997438849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G037082F01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G037082F01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G037082F01LogH5_exact : hsum (q11EdgeS003G037082F01LogY ^ 2) 5 1 = q11EdgeS003G037082F01LogH5 := by
  have hBridge1 : q11EdgeS003G037082F01LogY = N3.frac (-103268669759) (2095754585793) := rfl
  have hInt2 : (2095754585793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2095754585793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4392187283872388997438849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-103268669759 : Int) * (-103268669759 : Int) * (4392187283872388997438849 : Int) = (10664418153793401118081 : Int) * 2095754585793 * 2095754585793 := rfl
  have hBridge6 : (q11EdgeS003G037082F01LogY * q11EdgeS003G037082F01LogY) = N3.frac (10664418153793401118081) (4392187283872388997438849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G037082F01LogY ^ 2) = (q11EdgeS003G037082F01LogY * q11EdgeS003G037082F01LogY) := pow_two q11EdgeS003G037082F01LogY
  have hBridge8 : (q11EdgeS003G037082F01LogY ^ 2) = N3.frac (10664418153793401118081) (4392187283872388997438849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G037082F01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G037082F01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4392187283872388997438849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10664418153793401118081 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4392187283872388997438849 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G037082F01LogY ^ 2) * q11EdgeS003G037082F01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G037082F01LogY ^ 2) * q11EdgeS003G037082F01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G037082F01LogY ^ 2) * q11EdgeS003G037082F01LogH6)) = q11EdgeS003G037082F01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G037082F01LogY ^ 2) 5 0 q11EdgeS003G037082F01LogH6 q11EdgeS003G037082F01LogH5 q11EdgeS003G037082F01LogH6_exact hBridge32
theorem q11EdgeS003G037082F01LogH4_exact : hsum (q11EdgeS003G037082F01LogY ^ 2) 4 2 = q11EdgeS003G037082F01LogH4 := by
  have hBridge1 : q11EdgeS003G037082F01LogY = N3.frac (-103268669759) (2095754585793) := rfl
  have hInt2 : (2095754585793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2095754585793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4392187283872388997438849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-103268669759 : Int) * (-103268669759 : Int) * (4392187283872388997438849 : Int) = (10664418153793401118081 : Int) * 2095754585793 * 2095754585793 := rfl
  have hBridge6 : (q11EdgeS003G037082F01LogY * q11EdgeS003G037082F01LogY) = N3.frac (10664418153793401118081) (4392187283872388997438849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G037082F01LogY ^ 2) = (q11EdgeS003G037082F01LogY * q11EdgeS003G037082F01LogY) := pow_two q11EdgeS003G037082F01LogY
  have hBridge8 : (q11EdgeS003G037082F01LogY ^ 2) = N3.frac (10664418153793401118081) (4392187283872388997438849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G037082F01LogH4 = N3.frac (1792964440221497021551484) (16104686707532092990609113) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G037082F01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4392187283872388997438849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (48314060122596278971827339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10664418153793401118081 : Int) * (1 : Int) * (48314060122596278971827339 : Int) = (10664418153793401118081 : Int) * 4392187283872388997438849 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G037082F01LogY ^ 2) * q11EdgeS003G037082F01LogH5) = N3.frac (10664418153793401118081) (48314060122596278971827339) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (48314060122596278971827339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (16104686707532092990609113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 48314060122596278971827339 + (10664418153793401118081 : Int) * 9) * (16104686707532092990609113 : Int) = (1792964440221497021551484 : Int) * 9 * 48314060122596278971827339 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G037082F01LogY ^ 2) * q11EdgeS003G037082F01LogH5)) = N3.frac (1792964440221497021551484) (16104686707532092990609113) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (16104686707532092990609113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (16104686707532092990609113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1792964440221497021551484 : Int) * 16104686707532092990609113 = (1792964440221497021551484 : Int) * 16104686707532092990609113 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G037082F01LogY ^ 2) * q11EdgeS003G037082F01LogH5)) = q11EdgeS003G037082F01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G037082F01LogY ^ 2) 4 1 q11EdgeS003G037082F01LogH5 q11EdgeS003G037082F01LogH4 q11EdgeS003G037082F01LogH5_exact hBridge32
theorem q11EdgeS003G037082F01LogH3_exact : hsum (q11EdgeS003G037082F01LogY ^ 2) 3 3 = q11EdgeS003G037082F01LogH3 := by
  have hBridge1 : q11EdgeS003G037082F01LogY = N3.frac (-103268669759) (2095754585793) := rfl
  have hInt2 : (2095754585793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2095754585793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4392187283872388997438849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-103268669759 : Int) * (-103268669759 : Int) * (4392187283872388997438849 : Int) = (10664418153793401118081 : Int) * 2095754585793 * 2095754585793 := rfl
  have hBridge6 : (q11EdgeS003G037082F01LogY * q11EdgeS003G037082F01LogY) = N3.frac (10664418153793401118081) (4392187283872388997438849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G037082F01LogY ^ 2) = (q11EdgeS003G037082F01LogY * q11EdgeS003G037082F01LogY) := pow_two q11EdgeS003G037082F01LogY
  have hBridge8 : (q11EdgeS003G037082F01LogY ^ 2) = N3.frac (10664418153793401118081) (4392187283872388997438849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G037082F01LogH3 = N3.frac (70868646625248979731760607166337102261277813106365) (495143601172998054470042256041683614901758357416559) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G037082F01LogH4 = N3.frac (1792964440221497021551484) (16104686707532092990609113) := rfl
  have hInt19 : (4392187283872388997438849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16104686707532092990609113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (70734800167571150638577465148811944985965479630937 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10664418153793401118081 : Int) * (1792964440221497021551484 : Int) * (70734800167571150638577465148811944985965479630937 : Int) = (19120922525404156169020288217879610758904782204 : Int) * 4392187283872388997438849 * 16104686707532092990609113 := rfl
  have hBridge23 : ((q11EdgeS003G037082F01LogY ^ 2) * q11EdgeS003G037082F01LogH4) = N3.frac (19120922525404156169020288217879610758904782204) (70734800167571150638577465148811944985965479630937) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (70734800167571150638577465148811944985965479630937 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (495143601172998054470042256041683614901758357416559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 70734800167571150638577465148811944985965479630937 + (19120922525404156169020288217879610758904782204 : Int) * 7) * (495143601172998054470042256041683614901758357416559 : Int) = (70868646625248979731760607166337102261277813106365 : Int) * 7 * 70734800167571150638577465148811944985965479630937 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G037082F01LogY ^ 2) * q11EdgeS003G037082F01LogH4)) = N3.frac (70868646625248979731760607166337102261277813106365) (495143601172998054470042256041683614901758357416559) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (495143601172998054470042256041683614901758357416559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (495143601172998054470042256041683614901758357416559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (70868646625248979731760607166337102261277813106365 : Int) * 495143601172998054470042256041683614901758357416559 = (70868646625248979731760607166337102261277813106365 : Int) * 495143601172998054470042256041683614901758357416559 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G037082F01LogY ^ 2) * q11EdgeS003G037082F01LogH4)) = q11EdgeS003G037082F01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G037082F01LogY ^ 2) 3 2 q11EdgeS003G037082F01LogH4 q11EdgeS003G037082F01LogH3 q11EdgeS003G037082F01LogH4_exact hBridge32
theorem q11EdgeS003G037082F01LogH2_exact : hsum (q11EdgeS003G037082F01LogY ^ 2) 2 4 = q11EdgeS003G037082F01LogH2 := by
  have hBridge1 : q11EdgeS003G037082F01LogY = N3.frac (-103268669759) (2095754585793) := rfl
  have hInt2 : (2095754585793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2095754585793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4392187283872388997438849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-103268669759 : Int) * (-103268669759 : Int) * (4392187283872388997438849 : Int) = (10664418153793401118081 : Int) * 2095754585793 * 2095754585793 := rfl
  have hBridge6 : (q11EdgeS003G037082F01LogY * q11EdgeS003G037082F01LogY) = N3.frac (10664418153793401118081) (4392187283872388997438849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G037082F01LogY ^ 2) = (q11EdgeS003G037082F01LogY * q11EdgeS003G037082F01LogY) := pow_two q11EdgeS003G037082F01LogY
  have hBridge8 : (q11EdgeS003G037082F01LogY ^ 2) = N3.frac (10664418153793401118081) (4392187283872388997438849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G037082F01LogH2 = N3.frac (2178542293170849140997961355500349098068242443486830771478989138329110928416) (10873817143814118838213169859560766223914587424005476065491090852976112502955) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G037082F01LogH3 = N3.frac (70868646625248979731760607166337102261277813106365) (495143601172998054470042256041683614901758357416559) := rfl
  have hInt19 : (4392187283872388997438849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (495143601172998054470042256041683614901758357416559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2174763428762823767642633971912153244782917484801095213098218170595222500591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10664418153793401118081 : Int) * (70868646625248979731760607166337102261277813106365 : Int) * (2174763428762823767642633971912153244782917484801095213098218170595222500591 : Int) = (755772881605074671065476717639170657064991737147111676154193546777685565 : Int) * 4392187283872388997438849 * 495143601172998054470042256041683614901758357416559 := rfl
  have hBridge23 : ((q11EdgeS003G037082F01LogY ^ 2) * q11EdgeS003G037082F01LogH3) = N3.frac (755772881605074671065476717639170657064991737147111676154193546777685565) (2174763428762823767642633971912153244782917484801095213098218170595222500591) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2174763428762823767642633971912153244782917484801095213098218170595222500591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (10873817143814118838213169859560766223914587424005476065491090852976112502955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2174763428762823767642633971912153244782917484801095213098218170595222500591 + (755772881605074671065476717639170657064991737147111676154193546777685565 : Int) * 5) * (10873817143814118838213169859560766223914587424005476065491090852976112502955 : Int) = (2178542293170849140997961355500349098068242443486830771478989138329110928416 : Int) * 5 * 2174763428762823767642633971912153244782917484801095213098218170595222500591 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G037082F01LogY ^ 2) * q11EdgeS003G037082F01LogH3)) = N3.frac (2178542293170849140997961355500349098068242443486830771478989138329110928416) (10873817143814118838213169859560766223914587424005476065491090852976112502955) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (10873817143814118838213169859560766223914587424005476065491090852976112502955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (10873817143814118838213169859560766223914587424005476065491090852976112502955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2178542293170849140997961355500349098068242443486830771478989138329110928416 : Int) * 10873817143814118838213169859560766223914587424005476065491090852976112502955 = (2178542293170849140997961355500349098068242443486830771478989138329110928416 : Int) * 10873817143814118838213169859560766223914587424005476065491090852976112502955 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G037082F01LogY ^ 2) * q11EdgeS003G037082F01LogH3)) = q11EdgeS003G037082F01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G037082F01LogY ^ 2) 2 3 q11EdgeS003G037082F01LogH3 q11EdgeS003G037082F01LogH2 q11EdgeS003G037082F01LogH3_exact hBridge32
theorem q11EdgeS003G037082F01LogH1_exact : hsum (q11EdgeS003G037082F01LogY ^ 2) 1 5 = q11EdgeS003G037082F01LogH1 := by
  have hBridge1 : q11EdgeS003G037082F01LogY = N3.frac (-103268669759) (2095754585793) := rfl
  have hInt2 : (2095754585793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2095754585793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4392187283872388997438849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-103268669759 : Int) * (-103268669759 : Int) * (4392187283872388997438849 : Int) = (10664418153793401118081 : Int) * 2095754585793 * 2095754585793 := rfl
  have hBridge6 : (q11EdgeS003G037082F01LogY * q11EdgeS003G037082F01LogY) = N3.frac (10664418153793401118081) (4392187283872388997438849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G037082F01LogY ^ 2) = (q11EdgeS003G037082F01LogY * q11EdgeS003G037082F01LogY) := pow_two q11EdgeS003G037082F01LogY
  have hBridge8 : (q11EdgeS003G037082F01LogY ^ 2) = N3.frac (10664418153793401118081) (4392187283872388997438849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G037082F01LogH1 = N3.frac (15943180014718082347226200535593137083080685231987148508269863276734498219723252212789999257669055961) (47759841386213953313475986767734968138417440448239287930306488157957962265784655902414785981944298795) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G037082F01LogH2 = N3.frac (2178542293170849140997961355500349098068242443486830771478989138329110928416) (10873817143814118838213169859560766223914587424005476065491090852976112502955) := rfl
  have hInt19 : (4392187283872388997438849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (10873817143814118838213169859560766223914587424005476065491090852976112502955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (47759841386213953313475986767734968138417440448239287930306488157957962265784655902414785981944298795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10664418153793401118081 : Int) * (2178542293170849140997961355500349098068242443486830771478989138329110928416 : Int) * (47759841386213953313475986767734968138417440448239287930306488157957962265784655902414785981944298795 : Int) = (23232885980097909400871613014814370274871749240719198167700557415177464461700245318403930354289696 : Int) * 4392187283872388997438849 * 10873817143814118838213169859560766223914587424005476065491090852976112502955 := rfl
  have hBridge23 : ((q11EdgeS003G037082F01LogY ^ 2) * q11EdgeS003G037082F01LogH2) = N3.frac (23232885980097909400871613014814370274871749240719198167700557415177464461700245318403930354289696) (47759841386213953313475986767734968138417440448239287930306488157957962265784655902414785981944298795) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (47759841386213953313475986767734968138417440448239287930306488157957962265784655902414785981944298795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (47759841386213953313475986767734968138417440448239287930306488157957962265784655902414785981944298795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 47759841386213953313475986767734968138417440448239287930306488157957962265784655902414785981944298795 + (23232885980097909400871613014814370274871749240719198167700557415177464461700245318403930354289696 : Int) * 3) * (47759841386213953313475986767734968138417440448239287930306488157957962265784655902414785981944298795 : Int) = (15943180014718082347226200535593137083080685231987148508269863276734498219723252212789999257669055961 : Int) * 3 * 47759841386213953313475986767734968138417440448239287930306488157957962265784655902414785981944298795 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G037082F01LogY ^ 2) * q11EdgeS003G037082F01LogH2)) = N3.frac (15943180014718082347226200535593137083080685231987148508269863276734498219723252212789999257669055961) (47759841386213953313475986767734968138417440448239287930306488157957962265784655902414785981944298795) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (47759841386213953313475986767734968138417440448239287930306488157957962265784655902414785981944298795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (47759841386213953313475986767734968138417440448239287930306488157957962265784655902414785981944298795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (15943180014718082347226200535593137083080685231987148508269863276734498219723252212789999257669055961 : Int) * 47759841386213953313475986767734968138417440448239287930306488157957962265784655902414785981944298795 = (15943180014718082347226200535593137083080685231987148508269863276734498219723252212789999257669055961 : Int) * 47759841386213953313475986767734968138417440448239287930306488157957962265784655902414785981944298795 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G037082F01LogY ^ 2) * q11EdgeS003G037082F01LogH2)) = q11EdgeS003G037082F01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G037082F01LogY ^ 2) 1 4 q11EdgeS003G037082F01LogH2 q11EdgeS003G037082F01LogH1 q11EdgeS003G037082F01LogH2_exact hBridge32
theorem q11EdgeS003G037082F01LogH0_exact : hsum (q11EdgeS003G037082F01LogY ^ 2) 0 6 = q11EdgeS003G037082F01LogH0 := by
  have hBridge1 : q11EdgeS003G037082F01LogY = N3.frac (-103268669759) (2095754585793) := rfl
  have hInt2 : (2095754585793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2095754585793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4392187283872388997438849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-103268669759 : Int) * (-103268669759 : Int) * (4392187283872388997438849 : Int) = (10664418153793401118081 : Int) * 2095754585793 * 2095754585793 := rfl
  have hBridge6 : (q11EdgeS003G037082F01LogY * q11EdgeS003G037082F01LogY) = N3.frac (10664418153793401118081) (4392187283872388997438849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G037082F01LogY ^ 2) = (q11EdgeS003G037082F01LogY * q11EdgeS003G037082F01LogY) := pow_two q11EdgeS003G037082F01LogY
  have hBridge8 : (q11EdgeS003G037082F01LogY ^ 2) = N3.frac (10664418153793401118081) (4392187283872388997438849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G037082F01LogH0 = N3.frac (209940192754669333066773132520927846919627450060051000542455899945599823234188028948696917163309875808224448383074965354817796) (209770168016291177405362580598168551649522469815301091260990605716556703488013627961960529144137512260628097334028632196886955) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G037082F01LogH1 = N3.frac (15943180014718082347226200535593137083080685231987148508269863276734498219723252212789999257669055961) (47759841386213953313475986767734968138417440448239287930306488157957962265784655902414785981944298795) := rfl
  have hInt19 : (4392187283872388997438849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (47759841386213953313475986767734968138417440448239287930306488157957962265784655902414785981944298795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (209770168016291177405362580598168551649522469815301091260990605716556703488013627961960529144137512260628097334028632196886955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10664418153793401118081 : Int) * (15943180014718082347226200535593137083080685231987148508269863276734498219723252212789999257669055961 : Int) * (209770168016291177405362580598168551649522469815301091260990605716556703488013627961960529144137512260628097334028632196886955 : Int) = (170024738378155661410551922759295270104980244749909281465294229043119746174400986736388019172363547596351049046333157930841 : Int) * 4392187283872388997438849 * 47759841386213953313475986767734968138417440448239287930306488157957962265784655902414785981944298795 := rfl
  have hBridge23 : ((q11EdgeS003G037082F01LogY ^ 2) * q11EdgeS003G037082F01LogH1) = N3.frac (170024738378155661410551922759295270104980244749909281465294229043119746174400986736388019172363547596351049046333157930841) (209770168016291177405362580598168551649522469815301091260990605716556703488013627961960529144137512260628097334028632196886955) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (209770168016291177405362580598168551649522469815301091260990605716556703488013627961960529144137512260628097334028632196886955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (209770168016291177405362580598168551649522469815301091260990605716556703488013627961960529144137512260628097334028632196886955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 209770168016291177405362580598168551649522469815301091260990605716556703488013627961960529144137512260628097334028632196886955 + (170024738378155661410551922759295270104980244749909281465294229043119746174400986736388019172363547596351049046333157930841 : Int) * 1) * (209770168016291177405362580598168551649522469815301091260990605716556703488013627961960529144137512260628097334028632196886955 : Int) = (209940192754669333066773132520927846919627450060051000542455899945599823234188028948696917163309875808224448383074965354817796 : Int) * 1 * 209770168016291177405362580598168551649522469815301091260990605716556703488013627961960529144137512260628097334028632196886955 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G037082F01LogY ^ 2) * q11EdgeS003G037082F01LogH1)) = N3.frac (209940192754669333066773132520927846919627450060051000542455899945599823234188028948696917163309875808224448383074965354817796) (209770168016291177405362580598168551649522469815301091260990605716556703488013627961960529144137512260628097334028632196886955) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (209770168016291177405362580598168551649522469815301091260990605716556703488013627961960529144137512260628097334028632196886955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (209770168016291177405362580598168551649522469815301091260990605716556703488013627961960529144137512260628097334028632196886955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (209940192754669333066773132520927846919627450060051000542455899945599823234188028948696917163309875808224448383074965354817796 : Int) * 209770168016291177405362580598168551649522469815301091260990605716556703488013627961960529144137512260628097334028632196886955 = (209940192754669333066773132520927846919627450060051000542455899945599823234188028948696917163309875808224448383074965354817796 : Int) * 209770168016291177405362580598168551649522469815301091260990605716556703488013627961960529144137512260628097334028632196886955 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G037082F01LogY ^ 2) * q11EdgeS003G037082F01LogH1)) = q11EdgeS003G037082F01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G037082F01LogY ^ 2) 0 5 q11EdgeS003G037082F01LogH1 q11EdgeS003G037082F01LogH0 q11EdgeS003G037082F01LogH1_exact hBridge32
theorem q11EdgeS003G037082F01LogP0_exact : (q11EdgeS003G037082F01LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G037082F01LogP0 := by
  have hBridge1 : q11EdgeS003G037082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G037082F01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G037082F01LogP1_exact : (q11EdgeS003G037082F01LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G037082F01LogP1 := by
  have hBridge1 : q11EdgeS003G037082F01LogP1 = N3.frac (10664418153793401118081) (4392187283872388997438849) := rfl
  have hBridge2 : q11EdgeS003G037082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G037082F01LogY = N3.frac (-103268669759) (2095754585793) := rfl
  have hInt4 : (2095754585793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2095754585793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4392187283872388997438849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-103268669759 : Int) * (-103268669759 : Int) * (4392187283872388997438849 : Int) = (10664418153793401118081 : Int) * 2095754585793 * 2095754585793 := rfl
  have hBridge8 : (q11EdgeS003G037082F01LogY * q11EdgeS003G037082F01LogY) = N3.frac (10664418153793401118081) (4392187283872388997438849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G037082F01LogY ^ 2) = (q11EdgeS003G037082F01LogY * q11EdgeS003G037082F01LogY) := pow_two q11EdgeS003G037082F01LogY
  have hBridge10 : (q11EdgeS003G037082F01LogY ^ 2) = N3.frac (10664418153793401118081) (4392187283872388997438849) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4392187283872388997438849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4392187283872388997438849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (10664418153793401118081 : Int) * (4392187283872388997438849 : Int) = (10664418153793401118081 : Int) * 1 * 4392187283872388997438849 := rfl
  have hBridge15 : (q11EdgeS003G037082F01LogP0 * (q11EdgeS003G037082F01LogY ^ 2)) = N3.frac (10664418153793401118081) (4392187283872388997438849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4392187283872388997438849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4392187283872388997438849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (10664418153793401118081 : Int) * 4392187283872388997438849 = (10664418153793401118081 : Int) * 4392187283872388997438849 := rfl
  have hBridge19 : (q11EdgeS003G037082F01LogP0 * (q11EdgeS003G037082F01LogY ^ 2)) = q11EdgeS003G037082F01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G037082F01LogY ^ 2) 0 q11EdgeS003G037082F01LogP0 q11EdgeS003G037082F01LogP1 q11EdgeS003G037082F01LogP0_exact hBridge19
theorem q11EdgeS003G037082F01LogP2_exact : (q11EdgeS003G037082F01LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G037082F01LogP2 := by
  have hBridge1 : q11EdgeS003G037082F01LogP2 = N3.frac (113729814558958253982176511182958180905122561) (19291309136610313810521126858766894087081494444801) := rfl
  have hBridge2 : q11EdgeS003G037082F01LogP1 = N3.frac (10664418153793401118081) (4392187283872388997438849) := rfl
  have hBridge3 : q11EdgeS003G037082F01LogY = N3.frac (-103268669759) (2095754585793) := rfl
  have hInt4 : (2095754585793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2095754585793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4392187283872388997438849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-103268669759 : Int) * (-103268669759 : Int) * (4392187283872388997438849 : Int) = (10664418153793401118081 : Int) * 2095754585793 * 2095754585793 := rfl
  have hBridge8 : (q11EdgeS003G037082F01LogY * q11EdgeS003G037082F01LogY) = N3.frac (10664418153793401118081) (4392187283872388997438849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G037082F01LogY ^ 2) = (q11EdgeS003G037082F01LogY * q11EdgeS003G037082F01LogY) := pow_two q11EdgeS003G037082F01LogY
  have hBridge10 : (q11EdgeS003G037082F01LogY ^ 2) = N3.frac (10664418153793401118081) (4392187283872388997438849) := hBridge9.trans hBridge8
  have hInt11 : (4392187283872388997438849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4392187283872388997438849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (19291309136610313810521126858766894087081494444801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (10664418153793401118081 : Int) * (10664418153793401118081 : Int) * (19291309136610313810521126858766894087081494444801 : Int) = (113729814558958253982176511182958180905122561 : Int) * 4392187283872388997438849 * 4392187283872388997438849 := rfl
  have hBridge15 : (q11EdgeS003G037082F01LogP1 * (q11EdgeS003G037082F01LogY ^ 2)) = N3.frac (113729814558958253982176511182958180905122561) (19291309136610313810521126858766894087081494444801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (19291309136610313810521126858766894087081494444801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (19291309136610313810521126858766894087081494444801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (113729814558958253982176511182958180905122561 : Int) * 19291309136610313810521126858766894087081494444801 = (113729814558958253982176511182958180905122561 : Int) * 19291309136610313810521126858766894087081494444801 := rfl
  have hBridge19 : (q11EdgeS003G037082F01LogP1 * (q11EdgeS003G037082F01LogY ^ 2)) = q11EdgeS003G037082F01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G037082F01LogY ^ 2) 1 q11EdgeS003G037082F01LogP1 q11EdgeS003G037082F01LogP2 q11EdgeS003G037082F01LogP1_exact hBridge19
theorem q11EdgeS003G037082F01LogP3_exact : (q11EdgeS003G037082F01LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G037082F01LogP3 := by
  have hBridge1 : q11EdgeS003G037082F01LogP3 = N3.frac (1212862299010111454566929994913809143302901830901439937477738125441) (84731042679071055882180544360213762783750031875367345964865643010203474049) := rfl
  have hBridge2 : q11EdgeS003G037082F01LogP2 = N3.frac (113729814558958253982176511182958180905122561) (19291309136610313810521126858766894087081494444801) := rfl
  have hBridge3 : q11EdgeS003G037082F01LogY = N3.frac (-103268669759) (2095754585793) := rfl
  have hInt4 : (2095754585793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2095754585793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4392187283872388997438849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-103268669759 : Int) * (-103268669759 : Int) * (4392187283872388997438849 : Int) = (10664418153793401118081 : Int) * 2095754585793 * 2095754585793 := rfl
  have hBridge8 : (q11EdgeS003G037082F01LogY * q11EdgeS003G037082F01LogY) = N3.frac (10664418153793401118081) (4392187283872388997438849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G037082F01LogY ^ 2) = (q11EdgeS003G037082F01LogY * q11EdgeS003G037082F01LogY) := pow_two q11EdgeS003G037082F01LogY
  have hBridge10 : (q11EdgeS003G037082F01LogY ^ 2) = N3.frac (10664418153793401118081) (4392187283872388997438849) := hBridge9.trans hBridge8
  have hInt11 : (19291309136610313810521126858766894087081494444801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4392187283872388997438849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (84731042679071055882180544360213762783750031875367345964865643010203474049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (113729814558958253982176511182958180905122561 : Int) * (10664418153793401118081 : Int) * (84731042679071055882180544360213762783750031875367345964865643010203474049 : Int) = (1212862299010111454566929994913809143302901830901439937477738125441 : Int) * 19291309136610313810521126858766894087081494444801 * 4392187283872388997438849 := rfl
  have hBridge15 : (q11EdgeS003G037082F01LogP2 * (q11EdgeS003G037082F01LogY ^ 2)) = N3.frac (1212862299010111454566929994913809143302901830901439937477738125441) (84731042679071055882180544360213762783750031875367345964865643010203474049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (84731042679071055882180544360213762783750031875367345964865643010203474049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (84731042679071055882180544360213762783750031875367345964865643010203474049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1212862299010111454566929994913809143302901830901439937477738125441 : Int) * 84731042679071055882180544360213762783750031875367345964865643010203474049 = (1212862299010111454566929994913809143302901830901439937477738125441 : Int) * 84731042679071055882180544360213762783750031875367345964865643010203474049 := rfl
  have hBridge19 : (q11EdgeS003G037082F01LogP2 * (q11EdgeS003G037082F01LogY ^ 2)) = q11EdgeS003G037082F01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G037082F01LogY ^ 2) 2 q11EdgeS003G037082F01LogP2 q11EdgeS003G037082F01LogP3 q11EdgeS003G037082F01LogP2_exact hBridge19
theorem q11EdgeS003G037082F01LogP4_exact : (q11EdgeS003G037082F01LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G037082F01LogP4 := by
  have hBridge1 : q11EdgeS003G037082F01LogP4 = N3.frac (12934470719615032830749717558816851389829116480565415488965759940840895694244810431198721) (372154608204264571273838857930402349130525509986280165690699907724347757915205110927907423235929601) := rfl
  have hBridge2 : q11EdgeS003G037082F01LogP3 = N3.frac (1212862299010111454566929994913809143302901830901439937477738125441) (84731042679071055882180544360213762783750031875367345964865643010203474049) := rfl
  have hBridge3 : q11EdgeS003G037082F01LogY = N3.frac (-103268669759) (2095754585793) := rfl
  have hInt4 : (2095754585793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2095754585793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4392187283872388997438849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-103268669759 : Int) * (-103268669759 : Int) * (4392187283872388997438849 : Int) = (10664418153793401118081 : Int) * 2095754585793 * 2095754585793 := rfl
  have hBridge8 : (q11EdgeS003G037082F01LogY * q11EdgeS003G037082F01LogY) = N3.frac (10664418153793401118081) (4392187283872388997438849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G037082F01LogY ^ 2) = (q11EdgeS003G037082F01LogY * q11EdgeS003G037082F01LogY) := pow_two q11EdgeS003G037082F01LogY
  have hBridge10 : (q11EdgeS003G037082F01LogY ^ 2) = N3.frac (10664418153793401118081) (4392187283872388997438849) := hBridge9.trans hBridge8
  have hInt11 : (84731042679071055882180544360213762783750031875367345964865643010203474049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4392187283872388997438849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (372154608204264571273838857930402349130525509986280165690699907724347757915205110927907423235929601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1212862299010111454566929994913809143302901830901439937477738125441 : Int) * (10664418153793401118081 : Int) * (372154608204264571273838857930402349130525509986280165690699907724347757915205110927907423235929601 : Int) = (12934470719615032830749717558816851389829116480565415488965759940840895694244810431198721 : Int) * 84731042679071055882180544360213762783750031875367345964865643010203474049 * 4392187283872388997438849 := rfl
  have hBridge15 : (q11EdgeS003G037082F01LogP3 * (q11EdgeS003G037082F01LogY ^ 2)) = N3.frac (12934470719615032830749717558816851389829116480565415488965759940840895694244810431198721) (372154608204264571273838857930402349130525509986280165690699907724347757915205110927907423235929601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (372154608204264571273838857930402349130525509986280165690699907724347757915205110927907423235929601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (372154608204264571273838857930402349130525509986280165690699907724347757915205110927907423235929601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (12934470719615032830749717558816851389829116480565415488965759940840895694244810431198721 : Int) * 372154608204264571273838857930402349130525509986280165690699907724347757915205110927907423235929601 = (12934470719615032830749717558816851389829116480565415488965759940840895694244810431198721 : Int) * 372154608204264571273838857930402349130525509986280165690699907724347757915205110927907423235929601 := rfl
  have hBridge19 : (q11EdgeS003G037082F01LogP3 * (q11EdgeS003G037082F01LogY ^ 2)) = q11EdgeS003G037082F01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G037082F01LogY ^ 2) 3 q11EdgeS003G037082F01LogP3 q11EdgeS003G037082F01LogP4 q11EdgeS003G037082F01LogP3_exact hBridge19
theorem q11EdgeS003G037082F01LogP5_exact : (q11EdgeS003G037082F01LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G037082F01LogP5 := by
  have hBridge1 : q11EdgeS003G037082F01LogP5 = N3.frac (137938604351971752822666788239681623512637157135487728451722805864549603381872901047662729095827269966497174401) (1634572737789281901859968160505209493372902362197151360475251473116026260945560737365926201123149446186712446758664666469249) := rfl
  have hBridge2 : q11EdgeS003G037082F01LogP4 = N3.frac (12934470719615032830749717558816851389829116480565415488965759940840895694244810431198721) (372154608204264571273838857930402349130525509986280165690699907724347757915205110927907423235929601) := rfl
  have hBridge3 : q11EdgeS003G037082F01LogY = N3.frac (-103268669759) (2095754585793) := rfl
  have hInt4 : (2095754585793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2095754585793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4392187283872388997438849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-103268669759 : Int) * (-103268669759 : Int) * (4392187283872388997438849 : Int) = (10664418153793401118081 : Int) * 2095754585793 * 2095754585793 := rfl
  have hBridge8 : (q11EdgeS003G037082F01LogY * q11EdgeS003G037082F01LogY) = N3.frac (10664418153793401118081) (4392187283872388997438849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G037082F01LogY ^ 2) = (q11EdgeS003G037082F01LogY * q11EdgeS003G037082F01LogY) := pow_two q11EdgeS003G037082F01LogY
  have hBridge10 : (q11EdgeS003G037082F01LogY ^ 2) = N3.frac (10664418153793401118081) (4392187283872388997438849) := hBridge9.trans hBridge8
  have hInt11 : (372154608204264571273838857930402349130525509986280165690699907724347757915205110927907423235929601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4392187283872388997438849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1634572737789281901859968160505209493372902362197151360475251473116026260945560737365926201123149446186712446758664666469249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (12934470719615032830749717558816851389829116480565415488965759940840895694244810431198721 : Int) * (10664418153793401118081 : Int) * (1634572737789281901859968160505209493372902362197151360475251473116026260945560737365926201123149446186712446758664666469249 : Int) = (137938604351971752822666788239681623512637157135487728451722805864549603381872901047662729095827269966497174401 : Int) * 372154608204264571273838857930402349130525509986280165690699907724347757915205110927907423235929601 * 4392187283872388997438849 := rfl
  have hBridge15 : (q11EdgeS003G037082F01LogP4 * (q11EdgeS003G037082F01LogY ^ 2)) = N3.frac (137938604351971752822666788239681623512637157135487728451722805864549603381872901047662729095827269966497174401) (1634572737789281901859968160505209493372902362197151360475251473116026260945560737365926201123149446186712446758664666469249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1634572737789281901859968160505209493372902362197151360475251473116026260945560737365926201123149446186712446758664666469249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1634572737789281901859968160505209493372902362197151360475251473116026260945560737365926201123149446186712446758664666469249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (137938604351971752822666788239681623512637157135487728451722805864549603381872901047662729095827269966497174401 : Int) * 1634572737789281901859968160505209493372902362197151360475251473116026260945560737365926201123149446186712446758664666469249 = (137938604351971752822666788239681623512637157135487728451722805864549603381872901047662729095827269966497174401 : Int) * 1634572737789281901859968160505209493372902362197151360475251473116026260945560737365926201123149446186712446758664666469249 := rfl
  have hBridge19 : (q11EdgeS003G037082F01LogP4 * (q11EdgeS003G037082F01LogY ^ 2)) = q11EdgeS003G037082F01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G037082F01LogY ^ 2) 4 q11EdgeS003G037082F01LogP4 q11EdgeS003G037082F01LogP5 q11EdgeS003G037082F01LogP4_exact hBridge19
theorem q11EdgeS003G037082F01LogP6_exact : (q11EdgeS003G037082F01LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G037082F01LogP6 := by
  have hBridge1 : q11EdgeS003G037082F01LogP6 = N3.frac (1471034956360093005064663767519900818238147985364404430913448525942849438678215716236130184890112299919565334688299990933880651444481) (7179349593482560775012272448475842623387754422511003263998856776817274680166797674100176989952536479055915218507846075592471908348507896668616454401) := rfl
  have hBridge2 : q11EdgeS003G037082F01LogP5 = N3.frac (137938604351971752822666788239681623512637157135487728451722805864549603381872901047662729095827269966497174401) (1634572737789281901859968160505209493372902362197151360475251473116026260945560737365926201123149446186712446758664666469249) := rfl
  have hBridge3 : q11EdgeS003G037082F01LogY = N3.frac (-103268669759) (2095754585793) := rfl
  have hInt4 : (2095754585793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2095754585793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4392187283872388997438849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-103268669759 : Int) * (-103268669759 : Int) * (4392187283872388997438849 : Int) = (10664418153793401118081 : Int) * 2095754585793 * 2095754585793 := rfl
  have hBridge8 : (q11EdgeS003G037082F01LogY * q11EdgeS003G037082F01LogY) = N3.frac (10664418153793401118081) (4392187283872388997438849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G037082F01LogY ^ 2) = (q11EdgeS003G037082F01LogY * q11EdgeS003G037082F01LogY) := pow_two q11EdgeS003G037082F01LogY
  have hBridge10 : (q11EdgeS003G037082F01LogY ^ 2) = N3.frac (10664418153793401118081) (4392187283872388997438849) := hBridge9.trans hBridge8
  have hInt11 : (1634572737789281901859968160505209493372902362197151360475251473116026260945560737365926201123149446186712446758664666469249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4392187283872388997438849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (7179349593482560775012272448475842623387754422511003263998856776817274680166797674100176989952536479055915218507846075592471908348507896668616454401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (137938604351971752822666788239681623512637157135487728451722805864549603381872901047662729095827269966497174401 : Int) * (10664418153793401118081 : Int) * (7179349593482560775012272448475842623387754422511003263998856776817274680166797674100176989952536479055915218507846075592471908348507896668616454401 : Int) = (1471034956360093005064663767519900818238147985364404430913448525942849438678215716236130184890112299919565334688299990933880651444481 : Int) * 1634572737789281901859968160505209493372902362197151360475251473116026260945560737365926201123149446186712446758664666469249 * 4392187283872388997438849 := rfl
  have hBridge15 : (q11EdgeS003G037082F01LogP5 * (q11EdgeS003G037082F01LogY ^ 2)) = N3.frac (1471034956360093005064663767519900818238147985364404430913448525942849438678215716236130184890112299919565334688299990933880651444481) (7179349593482560775012272448475842623387754422511003263998856776817274680166797674100176989952536479055915218507846075592471908348507896668616454401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (7179349593482560775012272448475842623387754422511003263998856776817274680166797674100176989952536479055915218507846075592471908348507896668616454401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (7179349593482560775012272448475842623387754422511003263998856776817274680166797674100176989952536479055915218507846075592471908348507896668616454401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1471034956360093005064663767519900818238147985364404430913448525942849438678215716236130184890112299919565334688299990933880651444481 : Int) * 7179349593482560775012272448475842623387754422511003263998856776817274680166797674100176989952536479055915218507846075592471908348507896668616454401 = (1471034956360093005064663767519900818238147985364404430913448525942849438678215716236130184890112299919565334688299990933880651444481 : Int) * 7179349593482560775012272448475842623387754422511003263998856776817274680166797674100176989952536479055915218507846075592471908348507896668616454401 := rfl
  have hBridge19 : (q11EdgeS003G037082F01LogP5 * (q11EdgeS003G037082F01LogY ^ 2)) = q11EdgeS003G037082F01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G037082F01LogY ^ 2) 5 q11EdgeS003G037082F01LogP5 q11EdgeS003G037082F01LogP6 q11EdgeS003G037082F01LogP5_exact hBridge19
def q11EdgeS003G037082F01LogPositive : QI := ⟨((2940048461157 : Rat) / 1099511627776), ((2940048461159 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G037082F01LogPositive_exact : logPos q11EdgeS003G037082F01LogArgument q11EdgeS003G037082F01LogK = q11EdgeS003G037082F01LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G037082F01LogArgument q11EdgeS003G037082F01LogK q11EdgeS003G037082F01LogDown q11EdgeS003G037082F01LogUp q11EdgeS003G037082F01LogY q11EdgeS003G037082F01LogH0 q11EdgeS003G037082F01LogP6 q11EdgeS003G037082F01LogPositive
    q11EdgeS003G037082F01LogDown_exact q11EdgeS003G037082F01LogUp_exact q11EdgeS003G037082F01LogY_exact q11EdgeS003G037082F01LogH0_exact q11EdgeS003G037082F01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G037082F01LogDown = N3.frac (996242958017) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G037082F01LogUp = N3.frac (498121479009) (549755813888) := rfl
  have hBridge6 : q11EdgeS003G037082F01LogY = N3.frac (-103268669759) (2095754585793) := rfl
  have hBridge7 : q11EdgeS003G037082F01LogH0 = N3.frac (209940192754669333066773132520927846919627450060051000542455899945599823234188028948696917163309875808224448383074965354817796) (209770168016291177405362580598168551649522469815301091260990605716556703488013627961960529144137512260628097334028632196886955) := rfl
  have hBridge8 : q11EdgeS003G037082F01LogP6 = N3.frac (1471034956360093005064663767519900818238147985364404430913448525942849438678215716236130184890112299919565334688299990933880651444481) (7179349593482560775012272448475842623387754422511003263998856776817274680166797674100176989952536479055915218507846075592471908348507896668616454401) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (996242958017 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 996242958016 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G037082F01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2095754585793 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2095754585792 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-103268669759 : Int) * 1 < (0 : Int) * 2095754585793 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 103268669758 rfl
  have hBridge16 : q11EdgeS003G037082F01LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G037082F01LogY) = N3.frac (103268669759) (2095754585793) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-103268669759) (2095754585793))
  have hInt18 : (2095754585793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (209770168016291177405362580598168551649522469815301091260990605716556703488013627961960529144137512260628097334028632196886955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (439626791582710332979255935558496311136643690634012683729258258942366472080719519209757791516687016802006097190294863633789164000070030315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-103268669759 : Int) * (209940192754669333066773132520927846919627450060051000542455899945599823234188028948696917163309875808224448383074965354817796 : Int) * (439626791582710332979255935558496311136643690634012683729258258942366472080719519209757791516687016802006097190294863633789164000070030315 : Int) = (-21680244434722751861717373318077640979809912555562671493716408190303294210740138880014113891919226636222833776221710122167045234740231164 : Int) * 2095754585793 * 209770168016291177405362580598168551649522469815301091260990605716556703488013627961960529144137512260628097334028632196886955 := rfl
  have hBridge22 : (q11EdgeS003G037082F01LogY * q11EdgeS003G037082F01LogH0) = N3.frac (-21680244434722751861717373318077640979809912555562671493716408190303294210740138880014113891919226636222833776221710122167045234740231164) (439626791582710332979255935558496311136643690634012683729258258942366472080719519209757791516687016802006097190294863633789164000070030315) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (439626791582710332979255935558496311136643690634012683729258258942366472080719519209757791516687016802006097190294863633789164000070030315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (439626791582710332979255935558496311136643690634012683729258258942366472080719519209757791516687016802006097190294863633789164000070030315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-21680244434722751861717373318077640979809912555562671493716408190303294210740138880014113891919226636222833776221710122167045234740231164 : Int) * (439626791582710332979255935558496311136643690634012683729258258942366472080719519209757791516687016802006097190294863633789164000070030315 : Int) = (-43360488869445503723434746636155281959619825111125342987432816380606588421480277760028227783838453272445667552443420244334090469480462328 : Int) * 1 * 439626791582710332979255935558496311136643690634012683729258258942366472080719519209757791516687016802006097190294863633789164000070030315 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G037082F01LogY * q11EdgeS003G037082F01LogH0)) = N3.frac (-43360488869445503723434746636155281959619825111125342987432816380606588421480277760028227783838453272445667552443420244334090469480462328) (439626791582710332979255935558496311136643690634012683729258258942366472080719519209757791516687016802006097190294863633789164000070030315) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2095754585793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (7179349593482560775012272448475842623387754422511003263998856776817274680166797674100176989952536479055915218507846075592471908348507896668616454401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (15046154833552187089404794109747155491344657764177951560526795113124218542180073611635052231565967611393552218450436039673901531349915425672325921975552026924993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (103268669759 : Int) * (1471034956360093005064663767519900818238147985364404430913448525942849438678215716236130184890112299919565334688299990933880651444481 : Int) * (15046154833552187089404794109747155491344657764177951560526795113124218542180073611635052231565967611393552218450436039673901531349915425672325921975552026924993 : Int) = (151911823112295421226548677048385388059069188516367846449717246537437462790319180267352582527548618804817554810750358964873614998339894712150079 : Int) * 2095754585793 * 7179349593482560775012272448475842623387754422511003263998856776817274680166797674100176989952536479055915218507846075592471908348507896668616454401 := rfl
  have hBridge32 : ((-q11EdgeS003G037082F01LogY) * q11EdgeS003G037082F01LogP6) = N3.frac (151911823112295421226548677048385388059069188516367846449717246537437462790319180267352582527548618804817554810750358964873614998339894712150079) (15046154833552187089404794109747155491344657764177951560526795113124218542180073611635052231565967611393552218450436039673901531349915425672325921975552026924993) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2095754585793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2095754585793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4392187283872388997438849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-103268669759 : Int) * (-103268669759 : Int) * (4392187283872388997438849 : Int) = (10664418153793401118081 : Int) * 2095754585793 * 2095754585793 := rfl
  have hBridge37 : (q11EdgeS003G037082F01LogY * q11EdgeS003G037082F01LogY) = N3.frac (10664418153793401118081) (4392187283872388997438849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G037082F01LogY ^ 2) = (q11EdgeS003G037082F01LogY * q11EdgeS003G037082F01LogY) := pow_two q11EdgeS003G037082F01LogY
  have hBridge39 : (q11EdgeS003G037082F01LogY ^ 2) = N3.frac (10664418153793401118081) (4392187283872388997438849) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4392187283872388997438849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4392187283872388997438849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4392187283872388997438849 - (10664418153793401118081 : Int) * 1) * (4392187283872388997438849 : Int) = (4381522865718595596320768 : Int) * 1 * 4392187283872388997438849 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G037082F01LogY ^ 2)) = N3.frac (4381522865718595596320768) (4392187283872388997438849) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (15046154833552187089404794109747155491344657764177951560526795113124218542180073611635052231565967611393552218450436039673901531349915425672325921975552026924993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4392187283872388997438849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (15009622127549210953841588369154606506506314447063729159749808442124775867959498002044526022135258034662976083861403487130991922501867420421851967601973684862976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4381522865718595596320768 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (151911823112295421226548677048385388059069188516367846449717246537437462790319180267352582527548618804817554810750358964873614998339894712150079 : Int) * 4392187283872388997438849 * (15009622127549210953841588369154606506506314447063729159749808442124775867959498002044526022135258034662976083861403487130991922501867420421851967601973684862976 : Int) = (151911823112295421226548677048385388059069188516367846449717246537437462790319180267352582527548618804817554810750358964873614998339894712150079 : Int) * 15046154833552187089404794109747155491344657764177951560526795113124218542180073611635052231565967611393552218450436039673901531349915425672325921975552026924993 * (4381522865718595596320768 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G037082F01LogY) * q11EdgeS003G037082F01LogP6) / ((1 : Rat) - (q11EdgeS003G037082F01LogY ^ 2))) = N3.frac (151911823112295421226548677048385388059069188516367846449717246537437462790319180267352582527548618804817554810750358964873614998339894712150079) (15009622127549210953841588369154606506506314447063729159749808442124775867959498002044526022135258034662976083861403487130991922501867420421851967601973684862976) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (15009622127549210953841588369154606506506314447063729159749808442124775867959498002044526022135258034662976083861403487130991922501867420421851967601973684862976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (7504811063774605476920794184577303253253157223531864579874904221062387933979749001022263011067629017331488041930701743565495961250933710210925983800986842431488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (151911823112295421226548677048385388059069188516367846449717246537437462790319180267352582527548618804817554810750358964873614998339894712150079 : Int) * (7504811063774605476920794184577303253253157223531864579874904221062387933979749001022263011067629017331488041930701743565495961250933710210925983800986842431488 : Int) = (151911823112295421226548677048385388059069188516367846449717246537437462790319180267352582527548618804817554810750358964873614998339894712150079 : Int) * 1 * 15009622127549210953841588369154606506506314447063729159749808442124775867959498002044526022135258034662976083861403487130991922501867420421851967601973684862976 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G037082F01LogY) * q11EdgeS003G037082F01LogP6) / ((1 : Rat) - (q11EdgeS003G037082F01LogY ^ 2)))) = N3.frac (151911823112295421226548677048385388059069188516367846449717246537437462790319180267352582527548618804817554810750358964873614998339894712150079) (7504811063774605476920794184577303253253157223531864579874904221062387933979749001022263011067629017331488041930701743565495961250933710210925983800986842431488) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge61 : (q11EdgeS003G037082F01LogK : Rat) = (4 : Rat) := by simp only [q11EdgeS003G037082F01LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS003G037082F01LogK : Rat) = N3.frac (4) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (4 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G037082F01LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((498121479009 : Int) * 1099511627776 - (996242958017 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS003G037082F01LogUp - q11EdgeS003G037082F01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (996242958017 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (996242958017 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (996242958017 : Int) = (1 : Int) * 1099511627776 * (996242958017 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G037082F01LogUp - q11EdgeS003G037082F01LogDown) / q11EdgeS003G037082F01LogDown) = N3.frac (1) (996242958017) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (439626791582710332979255935558496311136643690634012683729258258942366472080719519209757791516687016802006097190294863633789164000070030315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (7504811063774605476920794184577303253253157223531864579874904221062387933979749001022263011067629017331488041930701743565495961250933710210925983800986842431488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (2889352259553223108614505761062261752502465531059767863251838125109019354582203365393571259261037171672622896143320171272715945081609478431206503763379934336122880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-43360488869445503723434746636155281959619825111125342987432816380606588421480277760028227783838453272445667552443420244334090469480462328 : Int) * 7504811063774605476920794184577303253253157223531864579874904221062387933979749001022263011067629017331488041930701743565495961250933710210925983800986842431488 - (151911823112295421226548677048385388059069188516367846449717246537437462790319180267352582527548618804817554810750358964873614998339894712150079 : Int) * 439626791582710332979255935558496311136643690634012683729258258942366472080719519209757791516687016802006097190294863633789164000070030315) * (2889352259553223108614505761062261752502465531059767863251838125109019354582203365393571259261037171672622896143320171272715945081609478431206503763379934336122880 : Int) = (-284977460175318254673408689163435637012848644471880657476396338940088586573240163981147269224350716236446253983243695231431847349725885601149654193847988819822271 : Int) * 439626791582710332979255935558496311136643690634012683729258258942366472080719519209757791516687016802006097190294863633789164000070030315 * 7504811063774605476920794184577303253253157223531864579874904221062387933979749001022263011067629017331488041930701743565495961250933710210925983800986842431488 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G037082F01LogY * q11EdgeS003G037082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS003G037082F01LogY) * q11EdgeS003G037082F01LogP6) / ((1 : Rat) - (q11EdgeS003G037082F01LogY ^ 2))))) = N3.frac (-284977460175318254673408689163435637012848644471880657476396338940088586573240163981147269224350716236446253983243695231431847349725885601149654193847988819822271) (2889352259553223108614505761062261752502465531059767863251838125109019354582203365393571259261037171672622896143320171272715945081609478431206503763379934336122880) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (4 : Int) * (693147180559945309417 : Int) * (250000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G037082F01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (2889352259553223108614505761062261752502465531059767863251838125109019354582203365393571259261037171672622896143320171272715945081609478431206503763379934336122880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (275550104098627386914682937723375487566229394060112749409850895415212569673748337306363225866416661422025956739742295386573404796753833621140146614397042688000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-284977460175318254673408689163435637012848644471880657476396338940088586573240163981147269224350716236446253983243695231431847349725885601149654193847988819822271 : Int) * 250000000000000000000 + (693147180559945309417 : Int) * 2889352259553223108614505761062261752502465531059767863251838125109019354582203365393571259261037171672622896143320171272715945081609478431206503763379934336122880) * (275550104098627386914682937723375487566229394060112749409850895415212569673748337306363225866416661422025956739742295386573404796753833621140146614397042688000000000000000000000 : Int) = (736809542583463416659875416113275777995402142482814055382986862796602346156666297635173870611828265804482523358890420439099188124816655347536314868662302035187427879733226212209 : Int) * 2889352259553223108614505761062261752502465531059767863251838125109019354582203365393571259261037171672622896143320171272715945081609478431206503763379934336122880 * 250000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G037082F01LogY * q11EdgeS003G037082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS003G037082F01LogY) * q11EdgeS003G037082F01LogP6) / ((1 : Rat) - (q11EdgeS003G037082F01LogY ^ 2))))) + ((q11EdgeS003G037082F01LogK : Rat) * L2.lo)) = N3.frac (736809542583463416659875416113275777995402142482814055382986862796602346156666297635173870611828265804482523358890420439099188124816655347536314868662302035187427879733226212209) (275550104098627386914682937723375487566229394060112749409850895415212569673748337306363225866416661422025956739742295386573404796753833621140146614397042688000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (439626791582710332979255935558496311136643690634012683729258258942366472080719519209757791516687016802006097190294863633789164000070030315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (7504811063774605476920794184577303253253157223531864579874904221062387933979749001022263011067629017331488041930701743565495961250933710210925983800986842431488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (2889352259553223108614505761062261752502465531059767863251838125109019354582203365393571259261037171672622896143320171272715945081609478431206503763379934336122880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-43360488869445503723434746636155281959619825111125342987432816380606588421480277760028227783838453272445667552443420244334090469480462328 : Int) * 7504811063774605476920794184577303253253157223531864579874904221062387933979749001022263011067629017331488041930701743565495961250933710210925983800986842431488 + (151911823112295421226548677048385388059069188516367846449717246537437462790319180267352582527548618804817554810750358964873614998339894712150079 : Int) * 439626791582710332979255935558496311136643690634012683729258258942366472080719519209757791516687016802006097190294863633789164000070030315) * (2889352259553223108614505761062261752502465531059767863251838125109019354582203365393571259261037171672622896143320171272715945081609478431206503763379934336122880 : Int) = (-284977460175318137701304892695961292570367317215131851993121181336846820290960330154300920678581910374957707770807215521914643071949482648466105472129060464261441 : Int) * 439626791582710332979255935558496311136643690634012683729258258942366472080719519209757791516687016802006097190294863633789164000070030315 * 7504811063774605476920794184577303253253157223531864579874904221062387933979749001022263011067629017331488041930701743565495961250933710210925983800986842431488 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G037082F01LogY * q11EdgeS003G037082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS003G037082F01LogY) * q11EdgeS003G037082F01LogP6) / ((1 : Rat) - (q11EdgeS003G037082F01LogY ^ 2))))) = N3.frac (-284977460175318137701304892695961292570367317215131851993121181336846820290960330154300920678581910374957707770807215521914643071949482648466105472129060464261441) (2889352259553223108614505761062261752502465531059767863251838125109019354582203365393571259261037171672622896143320171272715945081609478431206503763379934336122880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (2889352259553223108614505761062261752502465531059767863251838125109019354582203365393571259261037171672622896143320171272715945081609478431206503763379934336122880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (996242958017 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (2889352259553223108614505761062261752502465531059767863251838125109019354582203365393571259261037171672622896143320171272715945081609478431206503763379934336122880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-284977460175318137701304892695961292570367317215131851993121181336846820290960330154300920678581910374957707770807215521914643071949482648466105472129060464261441 : Int) * 996242958017 + (1 : Int) * 2889352259553223108614505761062261752502465531059767863251838125109019354582203365393571259261037171672622896143320171272715945081609478431206503763379934336122880) * (2889352259553223108614505761062261752502465531059767863251838125109019354582203365393571259261037171672622896143320171272715945081609478431206503763379934336122880 : Int) = (-284977460172417889085942615894649792554283924982783397226819240628700098180759451746978930421192209031758439456543020406970775278689085828079062161671224568084801 : Int) * 2889352259553223108614505761062261752502465531059767863251838125109019354582203365393571259261037171672622896143320171272715945081609478431206503763379934336122880 * 996242958017 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G037082F01LogY * q11EdgeS003G037082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS003G037082F01LogY) * q11EdgeS003G037082F01LogP6) / ((1 : Rat) - (q11EdgeS003G037082F01LogY ^ 2))))) + ((q11EdgeS003G037082F01LogUp - q11EdgeS003G037082F01LogDown) / q11EdgeS003G037082F01LogDown)) = N3.frac (-284977460172417889085942615894649792554283924982783397226819240628700098180759451746978930421192209031758439456543020406970775278689085828079062161671224568084801) (2889352259553223108614505761062261752502465531059767863251838125109019354582203365393571259261037171672622896143320171272715945081609478431206503763379934336122880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (4 : Int) * (693147180559945309418 : Int) * (125000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G037082F01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (125000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (2889352259553223108614505761062261752502465531059767863251838125109019354582203365393571259261037171672622896143320171272715945081609478431206503763379934336122880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (275550104098627386914682937723375487566229394060112749409850895415212569673748337306363225866416661422025956739742295386573404796753833621140146614397042688000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-284977460172417889085942615894649792554283924982783397226819240628700098180759451746978930421192209031758439456543020406970775278689085828079062161671224568084801 : Int) * 125000000000000000000 + (346573590279972654709 : Int) * 2889352259553223108614505761062261752502465531059767863251838125109019354582203365393571259261037171672622896143320171272715945081609478431206503763379934336122880) * (275550104098627386914682937723375487566229394060112749409850895415212569673748337306363225866416661422025956739742295386573404796753833621140146614397042688000000000000000000000 : Int) = (736809542583740017077873108441442619206055709084886418975095299422619683941003156836090582058732192717387462968775142529930140164116627925409683686230432734866067865299701101711 : Int) * 2889352259553223108614505761062261752502465531059767863251838125109019354582203365393571259261037171672622896143320171272715945081609478431206503763379934336122880 * 125000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G037082F01LogY * q11EdgeS003G037082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS003G037082F01LogY) * q11EdgeS003G037082F01LogP6) / ((1 : Rat) - (q11EdgeS003G037082F01LogY ^ 2))))) + ((q11EdgeS003G037082F01LogUp - q11EdgeS003G037082F01LogDown) / q11EdgeS003G037082F01LogDown)) + ((q11EdgeS003G037082F01LogK : Rat) * L2.hi)) = N3.frac (736809542583740017077873108441442619206055709084886418975095299422619683941003156836090582058732192717387462968775142529930140164116627925409683686230432734866067865299701101711) (275550104098627386914682937723375487566229394060112749409850895415212569673748337306363225866416661422025956739742295386573404796753833621140146614397042688000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (275550104098627386914682937723375487566229394060112749409850895415212569673748337306363225866416661422025956739742295386573404796753833621140146614397042688000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (2940048461157 : Int) * 275550104098627386914682937723375487566229394060112749409850895415212569673748337306363225866416661422025956739742295386573404796753833621140146614397042688000000000000000000000 ≤ (736809542583463416659875416113275777995402142482814055382986862796602346156666297635173870611828265804482523358890420439099188124816655347536314868662302035187427879733226212209 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13242136996526613899022700530094797701718882931215648001559187549333788828745196540982114440875957687560922164889798319058895952131555023970546090247587280083913217948394717184 rfl
  have hInt115 : (736809542583463416659875416113275777995402142482814055382986862796602346156666297635173870611828265804482523358890420439099188124816655347536314868662302035187427879733226212209 : Int) * 1099511627776 < ((2940048461157 : Int)+1) * 275550104098627386914682937723375487566229394060112749409850895415212569673748337306363225866416661422025956739742295386573404796753833621140146614397042688000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 262307967102100773015660237193280689864510511128897101408291707865878780845003140765381111425540703734465034574852497067514508844622278597169600524149455407916086782051605282815 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G037082F01LogY * q11EdgeS003G037082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS003G037082F01LogY) * q11EdgeS003G037082F01LogP6) / ((1 : Rat) - (q11EdgeS003G037082F01LogY ^ 2))))) + ((q11EdgeS003G037082F01LogK : Rat) * L2.lo))) = N3.frac (2940048461157) 1099511627776 := root129_rdn_cert (2940048461157 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (275550104098627386914682937723375487566229394060112749409850895415212569673748337306363225866416661422025956739742295386573404796753833621140146614397042688000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((2940048461159 : Int)-1) * 275550104098627386914682937723375487566229394060112749409850895415212569673748337306363225866416661422025956739742295386573404796753833621140146614397042688000000000000000000000 < (736809542583740017077873108441442619206055709084886418975095299422619683941003156836090582058732192717387462968775142529930140164116627925409683686230432734866067865299701101711 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 41817408734063925338690516440540837600103236973968561166568711388370515870252893620847764069104027480864171228073704106985063805088390407966170861029795220159864428522148724735 rfl
  have hInt119 : (736809542583740017077873108441442619206055709084886418975095299422619683941003156836090582058732192717387462968775142529930140164116627925409683686230432734866067865299701101711 : Int) * 1099511627776 ≤ (2940048461159 : Int) * 275550104098627386914682937723375487566229394060112749409850895415212569673748337306363225866416661422025956739742295386573404796753833621140146614397042688000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 233732695364563461575992421282834649966126157086144188243282184026842053803495443685515461797312633941161785511668591279588340991665443213173975753367247467840135571477851275264 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G037082F01LogY * q11EdgeS003G037082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS003G037082F01LogY) * q11EdgeS003G037082F01LogP6) / ((1 : Rat) - (q11EdgeS003G037082F01LogY ^ 2))))) + ((q11EdgeS003G037082F01LogUp - q11EdgeS003G037082F01LogDown) / q11EdgeS003G037082F01LogDown)) + ((q11EdgeS003G037082F01LogK : Rat) * L2.hi))) = N3.frac (2940048461159) 1099511627776 := root129_rup_cert (2940048461159 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G037082F01LogPositive.lo = N3.frac (2940048461157) (1099511627776) := rfl
  have hBridge122 : q11EdgeS003G037082F01LogPositive.hi = N3.frac (2940048461159) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (2940048461157 : Int) * 1099511627776 = (2940048461157 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G037082F01LogY * q11EdgeS003G037082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS003G037082F01LogY) * q11EdgeS003G037082F01LogP6) / ((1 : Rat) - (q11EdgeS003G037082F01LogY ^ 2))))) + ((q11EdgeS003G037082F01LogK : Rat) * L2.lo))) = q11EdgeS003G037082F01LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (2940048461159 : Int) * 1099511627776 = (2940048461159 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G037082F01LogY * q11EdgeS003G037082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS003G037082F01LogY) * q11EdgeS003G037082F01LogP6) / ((1 : Rat) - (q11EdgeS003G037082F01LogY ^ 2))))) + ((q11EdgeS003G037082F01LogUp - q11EdgeS003G037082F01LogDown) / q11EdgeS003G037082F01LogDown)) + ((q11EdgeS003G037082F01LogK : Rat) * L2.hi))) = q11EdgeS003G037082F01LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G037082F01LogValue : QI := ⟨((2940048461157 : Rat) / 1099511627776), ((2940048461159 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G037082F01LogValue_exact : logI q11EdgeS003G037082F01LogArgument = q11EdgeS003G037082F01LogValue := by
  refine q11LogI082_exact q11EdgeS003G037082F01LogArgument q11EdgeS003G037082F01LogK q11EdgeS003G037082F01LogPositive q11EdgeS003G037082F01LogValue q11EdgeS003G037082F01LogK_exact q11EdgeS003G037082F01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G037082F01LogArgument = N3.frac (403296280178165125829131262303466735552949001) (27818825840013550286627689322685000025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (27818825840013550286627689322685000025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27818825840013550286627689322685000024999999 rfl
  have hInt7 : (0 : Int) * 27818825840013550286627689322685000025000000 < (403296280178165125829131262303466735552949001 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 403296280178165125829131262303466735552949000 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G037082F01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G037082F01LogPositive.lo = N3.frac (2940048461157) (1099511627776) := rfl
  have hBridge10 : q11EdgeS003G037082F01LogPositive.hi = N3.frac (2940048461159) (1099511627776) := rfl
  have hBridge11 : q11EdgeS003G037082F01LogValue.lo = N3.frac (2940048461157) (1099511627776) := rfl
  have hBridge12 : q11EdgeS003G037082F01LogValue.hi = N3.frac (2940048461159) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2940048461157 : Int) * 1099511627776 = (2940048461157 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS003G037082F01LogPositive.lo = q11EdgeS003G037082F01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2940048461159 : Int) * 1099511627776 = (2940048461159 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS003G037082F01LogPositive.hi = q11EdgeS003G037082F01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G037082F01AtanMagnitude : Rat := ((19902325041057201349501 : Rat) / 2682114490150000000000)
def q11EdgeS003G037082F01AtanReduced : Rat := ((2682114490150000000000 : Rat) / 19902325041057201349501)
def q11EdgeS003G037082F01AtanRatio : Rat := ((-9173867080457201349501 : Rat) / 82291414654378805398004)
def q11EdgeS003G037082F01AtanDown : Rat := ((-3830432057 : Rat) / 34359738368)
def q11EdgeS003G037082F01AtanUp : Rat := ((-122573825823 : Rat) / 1099511627776)
def q11EdgeS003G037082F01AtanIndex : Nat := 1
theorem q11EdgeS003G037082F01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G037082F01AtanArgument = q11EdgeS003G037082F01AtanMagnitude := by
  have hBridge1 : q11EdgeS003G037082F01AtanArgument = N3.frac (19902325041057201349501) (2682114490150000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (2682114490150000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2682114490149999999999 rfl
  have hInt5 : (0 : Int) * 2682114490150000000000 ≤ (19902325041057201349501 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19902325041057201349501 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G037082F01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G037082F01AtanMagnitude = N3.frac (19902325041057201349501) (2682114490150000000000) := rfl
  have hInt8 : (2682114490150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2682114490150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (19902325041057201349501 : Int) * 2682114490150000000000 = (19902325041057201349501 : Int) * 2682114490150000000000 := rfl
  have hBridge11 : q11EdgeS003G037082F01AtanArgument = q11EdgeS003G037082F01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G037082F01AtanReduced_exact : q11AtanPArg082 q11EdgeS003G037082F01AtanMagnitude = q11EdgeS003G037082F01AtanReduced := by
  have hBridge1 : q11EdgeS003G037082F01AtanMagnitude = N3.frac (19902325041057201349501) (2682114490150000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (2682114490150000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2682114490149999999999 rfl
  have hInt5 : (1 : Int) * 2682114490150000000000 < (19902325041057201349501 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17220210550907201349500 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G037082F01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2682114490150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (19902325041057201349501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (19902325041057201349501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 2682114490150000000000 * (19902325041057201349501 : Int) = (2682114490150000000000 : Int) * 1 * (19902325041057201349501 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G037082F01AtanMagnitude) = N3.frac (2682114490150000000000) (19902325041057201349501) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G037082F01AtanReduced = N3.frac (2682114490150000000000) (19902325041057201349501) := rfl
  have hInt14 : (19902325041057201349501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (19902325041057201349501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2682114490150000000000 : Int) * 19902325041057201349501 = (2682114490150000000000 : Int) * 19902325041057201349501 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G037082F01AtanMagnitude) = q11EdgeS003G037082F01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G037082F01AtanIndex_exact : atIdx q11EdgeS003G037082F01AtanReduced = q11EdgeS003G037082F01AtanIndex := by
  have hBridge1 : q11EdgeS003G037082F01AtanReduced = N3.frac (2682114490150000000000) (19902325041057201349501) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (19902325041057201349501 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19902325041057201349500 rfl
  have hInt12 : (1 : Int) * 19902325041057201349501 ≤ (2682114490150000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1554590880142798650499 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G037082F01AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (19902325041057201349501 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19902325041057201349500 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (2682114490150000000000 : Int) * 8 < (3 : Int) * 19902325041057201349501 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 38250059201971604048502 rfl
  have hBridge25 : q11EdgeS003G037082F01AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS003G037082F01AtanIndex]
theorem q11EdgeS003G037082F01AtanRatio_exact : (q11EdgeS003G037082F01AtanReduced - (q11EdgeS003G037082F01AtanIndex : Rat) / 4) / (1 + q11EdgeS003G037082F01AtanReduced * ((q11EdgeS003G037082F01AtanIndex : Rat) / 4)) = q11EdgeS003G037082F01AtanRatio := by
  have hBridge1 : q11EdgeS003G037082F01AtanReduced = N3.frac (2682114490150000000000) (19902325041057201349501) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS003G037082F01AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS003G037082F01AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS003G037082F01AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G037082F01AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (19902325041057201349501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (79609300164228805398004 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((2682114490150000000000 : Int) * 4 - (1 : Int) * 19902325041057201349501) * (79609300164228805398004 : Int) = (-9173867080457201349501 : Int) * 19902325041057201349501 * 4 := rfl
  have hBridge16 : (q11EdgeS003G037082F01AtanReduced - ((q11EdgeS003G037082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (-9173867080457201349501) (79609300164228805398004) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (19902325041057201349501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (19902325041057201349501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2682114490150000000000 : Int) * (1 : Int) * (19902325041057201349501 : Int) = (670528622537500000000 : Int) * 19902325041057201349501 * 4 := rfl
  have hBridge22 : (q11EdgeS003G037082F01AtanReduced * ((q11EdgeS003G037082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (670528622537500000000) (19902325041057201349501) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (19902325041057201349501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (19902325041057201349501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 19902325041057201349501 + (670528622537500000000 : Int) * 1) * (19902325041057201349501 : Int) = (20572853663594701349501 : Int) * 1 * 19902325041057201349501 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G037082F01AtanReduced * ((q11EdgeS003G037082F01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (20572853663594701349501) (19902325041057201349501) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (79609300164228805398004 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (19902325041057201349501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (82291414654378805398004 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (20572853663594701349501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-9173867080457201349501 : Int) * 19902325041057201349501 * (82291414654378805398004 : Int) = (-9173867080457201349501 : Int) * 79609300164228805398004 * (20572853663594701349501 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G037082F01AtanReduced - ((q11EdgeS003G037082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G037082F01AtanReduced * ((q11EdgeS003G037082F01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-9173867080457201349501) (82291414654378805398004) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G037082F01AtanRatio = N3.frac (-9173867080457201349501) (82291414654378805398004) := rfl
  have hInt35 : (82291414654378805398004 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (82291414654378805398004 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-9173867080457201349501 : Int) * 82291414654378805398004 = (-9173867080457201349501 : Int) * 82291414654378805398004 := rfl
  have hBridge38 : ((q11EdgeS003G037082F01AtanReduced - ((q11EdgeS003G037082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G037082F01AtanReduced * ((q11EdgeS003G037082F01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G037082F01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G037082F01AtanDown_exact : rdn q11EdgeS003G037082F01AtanRatio = q11EdgeS003G037082F01AtanDown := by
  have hBridge1 : q11EdgeS003G037082F01AtanRatio = N3.frac (-9173867080457201349501) (82291414654378805398004) := rfl
  have hInt2 : 0 < (82291414654378805398004 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-122573825824 : Int) * 82291414654378805398004 ≤ (-9173867080457201349501 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 22230637680904897915520 rfl
  have hInt4 : (-9173867080457201349501 : Int) * 1099511627776 < ((-122573825824 : Int)+1) * 82291414654378805398004 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 60060776973473907482483 rfl
  have hBridge5 : (rdn q11EdgeS003G037082F01AtanRatio) = N3.frac (-122573825824) 1099511627776 := root129_rdn_cert (-122573825824 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G037082F01AtanDown = N3.frac (-3830432057) (34359738368) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-122573825824 : Int) * 34359738368 = (-3830432057 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G037082F01AtanRatio) = q11EdgeS003G037082F01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G037082F01AtanUp_exact : rup q11EdgeS003G037082F01AtanRatio = q11EdgeS003G037082F01AtanUp := by
  have hBridge1 : q11EdgeS003G037082F01AtanRatio = N3.frac (-9173867080457201349501) (82291414654378805398004) := rfl
  have hInt2 : 0 < (82291414654378805398004 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-122573825823 : Int)-1) * 82291414654378805398004 < (-9173867080457201349501 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22230637680904897915519 rfl
  have hInt4 : (-9173867080457201349501 : Int) * 1099511627776 ≤ (-122573825823 : Int) * 82291414654378805398004 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 60060776973473907482484 rfl
  have hBridge5 : (rup q11EdgeS003G037082F01AtanRatio) = N3.frac (-122573825823) 1099511627776 := root129_rup_cert (-122573825823 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G037082F01AtanUp = N3.frac (-122573825823) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-122573825823 : Int) * 1099511627776 = (-122573825823 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G037082F01AtanRatio) = q11EdgeS003G037082F01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G037082F01AtanH0 : Rat := ((7914294781697468600319936738335907795668746856190500705801704825918199541136467055854156094841040165075882997 : Rat) / (3465 * 2 ^ 350))
def q11EdgeS003G037082F01AtanH1 : Rat := ((2227198443851748220344895211969557138007350178656443920355230382283228288283439920094587 : Rat) / (3465 * 2 ^ 280))
def q11EdgeS003G037082F01AtanH2 : Rat := ((1130308723711474557408070483989097394170197498351981605504816897557 : Rat) / (3465 * 2 ^ 210))
def q11EdgeS003G037082F01AtanH3 : Rat := ((136665637794663346920092162739911005281837535 : Rat) / (693 * 2 ^ 140))
def q11EdgeS003G037082F01AtanH4 : Rat := ((12854457940201885076423 : Rat) / (99 * 2 ^ 70))
def q11EdgeS003G037082F01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G037082F01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G037082F01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G037082F01AtanP1 : Rat := ((14672209743293251249 : Rat) / (1 * 2 ^ 70))
def q11EdgeS003G037082F01AtanP2 : Rat := ((215273738751189413714535434309040060001 : Rat) / (1 * 2 ^ 140))
def q11EdgeS003G037082F01AtanP3 : Rat := ((3158541447180367261506550615795199286889860239329328191249 : Rat) / (1 * 2 ^ 210))
def q11EdgeS003G037082F01AtanP4 : Rat := ((46342782595915350636998551031108478259495720890480441713906909553421680120001 : Rat) / (1 * 2 ^ 280))
def q11EdgeS003G037082F01AtanP5 : Rat := ((679951026335110118497819035588085281509939597420202239127017358687408255940379021288611763131249 : Rat) / (1 * 2 ^ 350))
def q11EdgeS003G037082F01AtanP6 : Rat := ((9976384073556248751333187913008392038047214970931495350807871389120111614306830174891001743485002754573337920180001 : Rat) / (1 * 2 ^ 420))
theorem q11EdgeS003G037082F01AtanH6_exact : hsum (-q11EdgeS003G037082F01AtanDown ^ 2) 6 0 = q11EdgeS003G037082F01AtanH6 := by
  have hBridge1 : q11EdgeS003G037082F01AtanDown = N3.frac (-3830432057) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-3830432057 : Int) * (-3830432057 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (14672209743293251249 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS003G037082F01AtanDown * q11EdgeS003G037082F01AtanDown) = N3.frac (14672209743293251249) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G037082F01AtanDown ^ 2) = (q11EdgeS003G037082F01AtanDown * q11EdgeS003G037082F01AtanDown) := pow_two q11EdgeS003G037082F01AtanDown
  have hBridge8 : (q11EdgeS003G037082F01AtanDown ^ 2) = N3.frac (14672209743293251249) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G037082F01AtanDown ^ 2)) = N3.frac (-14672209743293251249) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14672209743293251249) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G037082F01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G037082F01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G037082F01AtanH5_exact : hsum (-q11EdgeS003G037082F01AtanDown ^ 2) 5 1 = q11EdgeS003G037082F01AtanH5 := by
  have hBridge1 : q11EdgeS003G037082F01AtanDown = N3.frac (-3830432057) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-3830432057 : Int) * (-3830432057 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (14672209743293251249 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS003G037082F01AtanDown * q11EdgeS003G037082F01AtanDown) = N3.frac (14672209743293251249) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G037082F01AtanDown ^ 2) = (q11EdgeS003G037082F01AtanDown * q11EdgeS003G037082F01AtanDown) := pow_two q11EdgeS003G037082F01AtanDown
  have hBridge8 : (q11EdgeS003G037082F01AtanDown ^ 2) = N3.frac (14672209743293251249) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G037082F01AtanDown ^ 2)) = N3.frac (-14672209743293251249) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14672209743293251249) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G037082F01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G037082F01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-14672209743293251249 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G037082F01AtanDown ^ 2)) * q11EdgeS003G037082F01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G037082F01AtanDown ^ 2)) * q11EdgeS003G037082F01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G037082F01AtanDown ^ 2)) * q11EdgeS003G037082F01AtanH6)) = q11EdgeS003G037082F01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G037082F01AtanDown ^ 2) 5 0 q11EdgeS003G037082F01AtanH6 q11EdgeS003G037082F01AtanH5 q11EdgeS003G037082F01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_b21c2c53300c259f : q11EdgeS003G037082F01AtanH4 = N3.frac (12854457940201885076423) (((99 * 2 ^ 70 : Nat) : Int)) := by simp only [q11EdgeS003G037082F01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G037082F01AtanH4_exact : hsum (-q11EdgeS003G037082F01AtanDown ^ 2) 4 2 = q11EdgeS003G037082F01AtanH4 := by
  have hBridge1 : q11EdgeS003G037082F01AtanDown = N3.frac (-3830432057) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-3830432057 : Int) * (-3830432057 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (14672209743293251249 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS003G037082F01AtanDown * q11EdgeS003G037082F01AtanDown) = N3.frac (14672209743293251249) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G037082F01AtanDown ^ 2) = (q11EdgeS003G037082F01AtanDown * q11EdgeS003G037082F01AtanDown) := pow_two q11EdgeS003G037082F01AtanDown
  have hBridge8 : (q11EdgeS003G037082F01AtanDown ^ 2) = N3.frac (14672209743293251249) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G037082F01AtanDown ^ 2)) = N3.frac (-14672209743293251249) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14672209743293251249) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G037082F01AtanH4 = N3.frac (12854457940201885076423) (((99 * 2 ^ 70 : Nat) : Int)) := root158SharedFracBridge_b21c2c53300c259f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G037082F01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-14672209743293251249 : Int) * (1 : Int) * (((11 * 2 ^ 70 : Nat) : Int) : Int) = (-14672209743293251249 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G037082F01AtanDown ^ 2)) * q11EdgeS003G037082F01AtanH5) = N3.frac (-14672209743293251249) (((11 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 70 : Nat) : Int) + (-14672209743293251249 : Int) * 9) * (((99 * 2 ^ 70 : Nat) : Int) : Int) = (12854457940201885076423 : Int) * 9 * ((11 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G037082F01AtanDown ^ 2)) * q11EdgeS003G037082F01AtanH5)) = N3.frac (12854457940201885076423) (((99 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (12854457940201885076423 : Int) * ((99 * 2 ^ 70 : Nat) : Int) = (12854457940201885076423 : Int) * ((99 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G037082F01AtanDown ^ 2)) * q11EdgeS003G037082F01AtanH5)) = q11EdgeS003G037082F01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G037082F01AtanDown ^ 2) 4 1 q11EdgeS003G037082F01AtanH5 q11EdgeS003G037082F01AtanH4 q11EdgeS003G037082F01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_63feb60c3403830c : q11EdgeS003G037082F01AtanH3 = N3.frac (136665637794663346920092162739911005281837535) (((693 * 2 ^ 140 : Nat) : Int)) := by simp only [q11EdgeS003G037082F01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G037082F01AtanH3_exact : hsum (-q11EdgeS003G037082F01AtanDown ^ 2) 3 3 = q11EdgeS003G037082F01AtanH3 := by
  have hBridge1 : q11EdgeS003G037082F01AtanDown = N3.frac (-3830432057) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-3830432057 : Int) * (-3830432057 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (14672209743293251249 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS003G037082F01AtanDown * q11EdgeS003G037082F01AtanDown) = N3.frac (14672209743293251249) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G037082F01AtanDown ^ 2) = (q11EdgeS003G037082F01AtanDown * q11EdgeS003G037082F01AtanDown) := pow_two q11EdgeS003G037082F01AtanDown
  have hBridge8 : (q11EdgeS003G037082F01AtanDown ^ 2) = N3.frac (14672209743293251249) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G037082F01AtanDown ^ 2)) = N3.frac (-14672209743293251249) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14672209743293251249) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G037082F01AtanH3 = N3.frac (136665637794663346920092162739911005281837535) (((693 * 2 ^ 140 : Nat) : Int)) := root158SharedFracBridge_63feb60c3403830c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G037082F01AtanH4 = N3.frac (12854457940201885076423) (((99 * 2 ^ 70 : Nat) : Int)) := root158SharedFracBridge_b21c2c53300c259f
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-14672209743293251249 : Int) * (12854457940201885076423 : Int) * (((99 * 2 ^ 140 : Nat) : Int) : Int) = (-188603303034983395451442010300104505202327 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * ((99 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G037082F01AtanDown ^ 2)) * q11EdgeS003G037082F01AtanH4) = N3.frac (-188603303034983395451442010300104505202327) (((99 * 2 ^ 140 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 140 : Nat) : Int) + (-188603303034983395451442010300104505202327 : Int) * 7) * (((693 * 2 ^ 140 : Nat) : Int) : Int) = (136665637794663346920092162739911005281837535 : Int) * 7 * ((99 * 2 ^ 140 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G037082F01AtanDown ^ 2)) * q11EdgeS003G037082F01AtanH4)) = N3.frac (136665637794663346920092162739911005281837535) (((693 * 2 ^ 140 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (136665637794663346920092162739911005281837535 : Int) * ((693 * 2 ^ 140 : Nat) : Int) = (136665637794663346920092162739911005281837535 : Int) * ((693 * 2 ^ 140 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G037082F01AtanDown ^ 2)) * q11EdgeS003G037082F01AtanH4)) = q11EdgeS003G037082F01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G037082F01AtanDown ^ 2) 3 2 q11EdgeS003G037082F01AtanH4 q11EdgeS003G037082F01AtanH3 q11EdgeS003G037082F01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_958ca56c8f20c95a : q11EdgeS003G037082F01AtanH2 = N3.frac (1130308723711474557408070483989097394170197498351981605504816897557) (((3465 * 2 ^ 210 : Nat) : Int)) := by simp only [q11EdgeS003G037082F01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G037082F01AtanH2_exact : hsum (-q11EdgeS003G037082F01AtanDown ^ 2) 2 4 = q11EdgeS003G037082F01AtanH2 := by
  have hBridge1 : q11EdgeS003G037082F01AtanDown = N3.frac (-3830432057) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-3830432057 : Int) * (-3830432057 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (14672209743293251249 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS003G037082F01AtanDown * q11EdgeS003G037082F01AtanDown) = N3.frac (14672209743293251249) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G037082F01AtanDown ^ 2) = (q11EdgeS003G037082F01AtanDown * q11EdgeS003G037082F01AtanDown) := pow_two q11EdgeS003G037082F01AtanDown
  have hBridge8 : (q11EdgeS003G037082F01AtanDown ^ 2) = N3.frac (14672209743293251249) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G037082F01AtanDown ^ 2)) = N3.frac (-14672209743293251249) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14672209743293251249) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G037082F01AtanH2 = N3.frac (1130308723711474557408070483989097394170197498351981605504816897557) (((3465 * 2 ^ 210 : Nat) : Int)) := root158SharedFracBridge_958ca56c8f20c95a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G037082F01AtanH3 = N3.frac (136665637794663346920092162739911005281837535) (((693 * 2 ^ 140 : Nat) : Int)) := root158SharedFracBridge_63feb60c3403830c
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-14672209743293251249 : Int) * (136665637794663346920092162739911005281837535 : Int) * (((693 * 2 ^ 210 : Nat) : Int) : Int) = (-2005186902424245961064631904629301156567691306417847959153831215 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * ((693 * 2 ^ 140 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G037082F01AtanDown ^ 2)) * q11EdgeS003G037082F01AtanH3) = N3.frac (-2005186902424245961064631904629301156567691306417847959153831215) (((693 * 2 ^ 210 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 210 : Nat) : Int) + (-2005186902424245961064631904629301156567691306417847959153831215 : Int) * 5) * (((3465 * 2 ^ 210 : Nat) : Int) : Int) = (1130308723711474557408070483989097394170197498351981605504816897557 : Int) * 5 * ((693 * 2 ^ 210 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G037082F01AtanDown ^ 2)) * q11EdgeS003G037082F01AtanH3)) = N3.frac (1130308723711474557408070483989097394170197498351981605504816897557) (((3465 * 2 ^ 210 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1130308723711474557408070483989097394170197498351981605504816897557 : Int) * ((3465 * 2 ^ 210 : Nat) : Int) = (1130308723711474557408070483989097394170197498351981605504816897557 : Int) * ((3465 * 2 ^ 210 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G037082F01AtanDown ^ 2)) * q11EdgeS003G037082F01AtanH3)) = q11EdgeS003G037082F01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G037082F01AtanDown ^ 2) 2 3 q11EdgeS003G037082F01AtanH3 q11EdgeS003G037082F01AtanH2 q11EdgeS003G037082F01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_22b3578901840e02 : q11EdgeS003G037082F01AtanH1 = N3.frac (2227198443851748220344895211969557138007350178656443920355230382283228288283439920094587) (((3465 * 2 ^ 280 : Nat) : Int)) := by simp only [q11EdgeS003G037082F01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G037082F01AtanH1_exact : hsum (-q11EdgeS003G037082F01AtanDown ^ 2) 1 5 = q11EdgeS003G037082F01AtanH1 := by
  have hBridge1 : q11EdgeS003G037082F01AtanDown = N3.frac (-3830432057) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-3830432057 : Int) * (-3830432057 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (14672209743293251249 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS003G037082F01AtanDown * q11EdgeS003G037082F01AtanDown) = N3.frac (14672209743293251249) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G037082F01AtanDown ^ 2) = (q11EdgeS003G037082F01AtanDown * q11EdgeS003G037082F01AtanDown) := pow_two q11EdgeS003G037082F01AtanDown
  have hBridge8 : (q11EdgeS003G037082F01AtanDown ^ 2) = N3.frac (14672209743293251249) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G037082F01AtanDown ^ 2)) = N3.frac (-14672209743293251249) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14672209743293251249) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G037082F01AtanH1 = N3.frac (2227198443851748220344895211969557138007350178656443920355230382283228288283439920094587) (((3465 * 2 ^ 280 : Nat) : Int)) := root158SharedFracBridge_22b3578901840e02
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G037082F01AtanH2 = N3.frac (1130308723711474557408070483989097394170197498351981605504816897557) (((3465 * 2 ^ 210 : Nat) : Int)) := root158SharedFracBridge_958ca56c8f20c95a
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-14672209743293251249 : Int) * (1130308723711474557408070483989097394170197498351981605504816897557 : Int) * (((3465 * 2 ^ 280 : Nat) : Int) : Int) = (-16584126668968856567083290411607199164629720448777226690612950965206161128575895298693 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * ((3465 * 2 ^ 210 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G037082F01AtanDown ^ 2)) * q11EdgeS003G037082F01AtanH2) = N3.frac (-16584126668968856567083290411607199164629720448777226690612950965206161128575895298693) (((3465 * 2 ^ 280 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 280 : Nat) : Int) + (-16584126668968856567083290411607199164629720448777226690612950965206161128575895298693 : Int) * 3) * (((3465 * 2 ^ 280 : Nat) : Int) : Int) = (2227198443851748220344895211969557138007350178656443920355230382283228288283439920094587 : Int) * 3 * ((3465 * 2 ^ 280 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G037082F01AtanDown ^ 2)) * q11EdgeS003G037082F01AtanH2)) = N3.frac (2227198443851748220344895211969557138007350178656443920355230382283228288283439920094587) (((3465 * 2 ^ 280 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2227198443851748220344895211969557138007350178656443920355230382283228288283439920094587 : Int) * ((3465 * 2 ^ 280 : Nat) : Int) = (2227198443851748220344895211969557138007350178656443920355230382283228288283439920094587 : Int) * ((3465 * 2 ^ 280 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G037082F01AtanDown ^ 2)) * q11EdgeS003G037082F01AtanH2)) = q11EdgeS003G037082F01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G037082F01AtanDown ^ 2) 1 4 q11EdgeS003G037082F01AtanH2 q11EdgeS003G037082F01AtanH1 q11EdgeS003G037082F01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_2d163eb34dc219e5 : q11EdgeS003G037082F01AtanH0 = N3.frac (7914294781697468600319936738335907795668746856190500705801704825918199541136467055854156094841040165075882997) (((3465 * 2 ^ 350 : Nat) : Int)) := by simp only [q11EdgeS003G037082F01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G037082F01AtanH0_exact : hsum (-q11EdgeS003G037082F01AtanDown ^ 2) 0 6 = q11EdgeS003G037082F01AtanH0 := by
  have hBridge1 : q11EdgeS003G037082F01AtanDown = N3.frac (-3830432057) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-3830432057 : Int) * (-3830432057 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (14672209743293251249 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS003G037082F01AtanDown * q11EdgeS003G037082F01AtanDown) = N3.frac (14672209743293251249) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G037082F01AtanDown ^ 2) = (q11EdgeS003G037082F01AtanDown * q11EdgeS003G037082F01AtanDown) := pow_two q11EdgeS003G037082F01AtanDown
  have hBridge8 : (q11EdgeS003G037082F01AtanDown ^ 2) = N3.frac (14672209743293251249) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G037082F01AtanDown ^ 2)) = N3.frac (-14672209743293251249) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14672209743293251249) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G037082F01AtanH0 = N3.frac (7914294781697468600319936738335907795668746856190500705801704825918199541136467055854156094841040165075882997) (((3465 * 2 ^ 350 : Nat) : Int)) := root158SharedFracBridge_2d163eb34dc219e5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G037082F01AtanH1 = N3.frac (2227198443851748220344895211969557138007350178656443920355230382283228288283439920094587) (((3465 * 2 ^ 280 : Nat) : Int)) := root158SharedFracBridge_22b3578901840e02
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-14672209743293251249 : Int) * (2227198443851748220344895211969557138007350178656443920355230382283228288283439920094587 : Int) * (((3465 * 2 ^ 350 : Nat) : Int) : Int) = (-32677922708129187411557663885823454191350831277593387949040502557488224510132804108458191685545338835889163 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * ((3465 * 2 ^ 280 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G037082F01AtanDown ^ 2)) * q11EdgeS003G037082F01AtanH1) = N3.frac (-32677922708129187411557663885823454191350831277593387949040502557488224510132804108458191685545338835889163) (((3465 * 2 ^ 350 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 350 : Nat) : Int) + (-32677922708129187411557663885823454191350831277593387949040502557488224510132804108458191685545338835889163 : Int) * 1) * (((3465 * 2 ^ 350 : Nat) : Int) : Int) = (7914294781697468600319936738335907795668746856190500705801704825918199541136467055854156094841040165075882997 : Int) * 1 * ((3465 * 2 ^ 350 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G037082F01AtanDown ^ 2)) * q11EdgeS003G037082F01AtanH1)) = N3.frac (7914294781697468600319936738335907795668746856190500705801704825918199541136467055854156094841040165075882997) (((3465 * 2 ^ 350 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (7914294781697468600319936738335907795668746856190500705801704825918199541136467055854156094841040165075882997 : Int) * ((3465 * 2 ^ 350 : Nat) : Int) = (7914294781697468600319936738335907795668746856190500705801704825918199541136467055854156094841040165075882997 : Int) * ((3465 * 2 ^ 350 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G037082F01AtanDown ^ 2)) * q11EdgeS003G037082F01AtanH1)) = q11EdgeS003G037082F01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G037082F01AtanDown ^ 2) 0 5 q11EdgeS003G037082F01AtanH1 q11EdgeS003G037082F01AtanH0 q11EdgeS003G037082F01AtanH1_exact hBridge33
theorem q11EdgeS003G037082F01AtanP0_exact : (q11EdgeS003G037082F01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G037082F01AtanP0 := by
  have hBridge1 : q11EdgeS003G037082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G037082F01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_24ef4183d6ebe032 : q11EdgeS003G037082F01AtanP1 = N3.frac (14672209743293251249) (((1 * 2 ^ 70 : Nat) : Int)) := by simp only [q11EdgeS003G037082F01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G037082F01AtanP1_exact : (q11EdgeS003G037082F01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G037082F01AtanP1 := by
  have hBridge1 : q11EdgeS003G037082F01AtanP1 = N3.frac (14672209743293251249) (((1 * 2 ^ 70 : Nat) : Int)) := root158SharedFracBridge_24ef4183d6ebe032
  have hBridge2 : q11EdgeS003G037082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G037082F01AtanDown = N3.frac (-3830432057) (34359738368) := rfl
  have hInt4 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-3830432057 : Int) * (-3830432057 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (14672209743293251249 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS003G037082F01AtanDown * q11EdgeS003G037082F01AtanDown) = N3.frac (14672209743293251249) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G037082F01AtanDown ^ 2) = (q11EdgeS003G037082F01AtanDown * q11EdgeS003G037082F01AtanDown) := pow_two q11EdgeS003G037082F01AtanDown
  have hBridge10 : (q11EdgeS003G037082F01AtanDown ^ 2) = N3.frac (14672209743293251249) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (14672209743293251249 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (14672209743293251249 : Int) * 1 * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G037082F01AtanP0 * (q11EdgeS003G037082F01AtanDown ^ 2)) = N3.frac (14672209743293251249) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (14672209743293251249 : Int) * ((1 * 2 ^ 70 : Nat) : Int) = (14672209743293251249 : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G037082F01AtanP0 * (q11EdgeS003G037082F01AtanDown ^ 2)) = q11EdgeS003G037082F01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G037082F01AtanDown ^ 2) 0 q11EdgeS003G037082F01AtanP0 q11EdgeS003G037082F01AtanP1 q11EdgeS003G037082F01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_9ecca4be7c1f8235 : q11EdgeS003G037082F01AtanP2 = N3.frac (215273738751189413714535434309040060001) (((1 * 2 ^ 140 : Nat) : Int)) := by simp only [q11EdgeS003G037082F01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G037082F01AtanP2_exact : (q11EdgeS003G037082F01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G037082F01AtanP2 := by
  have hBridge1 : q11EdgeS003G037082F01AtanP2 = N3.frac (215273738751189413714535434309040060001) (((1 * 2 ^ 140 : Nat) : Int)) := root158SharedFracBridge_9ecca4be7c1f8235
  have hBridge2 : q11EdgeS003G037082F01AtanP1 = N3.frac (14672209743293251249) (((1 * 2 ^ 70 : Nat) : Int)) := root158SharedFracBridge_24ef4183d6ebe032
  have hBridge3 : q11EdgeS003G037082F01AtanDown = N3.frac (-3830432057) (34359738368) := rfl
  have hInt4 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-3830432057 : Int) * (-3830432057 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (14672209743293251249 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS003G037082F01AtanDown * q11EdgeS003G037082F01AtanDown) = N3.frac (14672209743293251249) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G037082F01AtanDown ^ 2) = (q11EdgeS003G037082F01AtanDown * q11EdgeS003G037082F01AtanDown) := pow_two q11EdgeS003G037082F01AtanDown
  have hBridge10 : (q11EdgeS003G037082F01AtanDown ^ 2) = N3.frac (14672209743293251249) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (14672209743293251249 : Int) * (14672209743293251249 : Int) * (((1 * 2 ^ 140 : Nat) : Int) : Int) = (215273738751189413714535434309040060001 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G037082F01AtanP1 * (q11EdgeS003G037082F01AtanDown ^ 2)) = N3.frac (215273738751189413714535434309040060001) (((1 * 2 ^ 140 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (215273738751189413714535434309040060001 : Int) * ((1 * 2 ^ 140 : Nat) : Int) = (215273738751189413714535434309040060001 : Int) * ((1 * 2 ^ 140 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G037082F01AtanP1 * (q11EdgeS003G037082F01AtanDown ^ 2)) = q11EdgeS003G037082F01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G037082F01AtanDown ^ 2) 1 q11EdgeS003G037082F01AtanP1 q11EdgeS003G037082F01AtanP2 q11EdgeS003G037082F01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_cdc1597b6c580ec9 : q11EdgeS003G037082F01AtanP3 = N3.frac (3158541447180367261506550615795199286889860239329328191249) (((1 * 2 ^ 210 : Nat) : Int)) := by simp only [q11EdgeS003G037082F01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G037082F01AtanP3_exact : (q11EdgeS003G037082F01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G037082F01AtanP3 := by
  have hBridge1 : q11EdgeS003G037082F01AtanP3 = N3.frac (3158541447180367261506550615795199286889860239329328191249) (((1 * 2 ^ 210 : Nat) : Int)) := root158SharedFracBridge_cdc1597b6c580ec9
  have hBridge2 : q11EdgeS003G037082F01AtanP2 = N3.frac (215273738751189413714535434309040060001) (((1 * 2 ^ 140 : Nat) : Int)) := root158SharedFracBridge_9ecca4be7c1f8235
  have hBridge3 : q11EdgeS003G037082F01AtanDown = N3.frac (-3830432057) (34359738368) := rfl
  have hInt4 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-3830432057 : Int) * (-3830432057 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (14672209743293251249 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS003G037082F01AtanDown * q11EdgeS003G037082F01AtanDown) = N3.frac (14672209743293251249) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G037082F01AtanDown ^ 2) = (q11EdgeS003G037082F01AtanDown * q11EdgeS003G037082F01AtanDown) := pow_two q11EdgeS003G037082F01AtanDown
  have hBridge10 : (q11EdgeS003G037082F01AtanDown ^ 2) = N3.frac (14672209743293251249) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (215273738751189413714535434309040060001 : Int) * (14672209743293251249 : Int) * (((1 * 2 ^ 210 : Nat) : Int) : Int) = (3158541447180367261506550615795199286889860239329328191249 : Int) * ((1 * 2 ^ 140 : Nat) : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G037082F01AtanP2 * (q11EdgeS003G037082F01AtanDown ^ 2)) = N3.frac (3158541447180367261506550615795199286889860239329328191249) (((1 * 2 ^ 210 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3158541447180367261506550615795199286889860239329328191249 : Int) * ((1 * 2 ^ 210 : Nat) : Int) = (3158541447180367261506550615795199286889860239329328191249 : Int) * ((1 * 2 ^ 210 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G037082F01AtanP2 * (q11EdgeS003G037082F01AtanDown ^ 2)) = q11EdgeS003G037082F01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G037082F01AtanDown ^ 2) 2 q11EdgeS003G037082F01AtanP2 q11EdgeS003G037082F01AtanP3 q11EdgeS003G037082F01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_71d656e94e0d6478 : q11EdgeS003G037082F01AtanP4 = N3.frac (46342782595915350636998551031108478259495720890480441713906909553421680120001) (((1 * 2 ^ 280 : Nat) : Int)) := by simp only [q11EdgeS003G037082F01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G037082F01AtanP4_exact : (q11EdgeS003G037082F01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G037082F01AtanP4 := by
  have hBridge1 : q11EdgeS003G037082F01AtanP4 = N3.frac (46342782595915350636998551031108478259495720890480441713906909553421680120001) (((1 * 2 ^ 280 : Nat) : Int)) := root158SharedFracBridge_71d656e94e0d6478
  have hBridge2 : q11EdgeS003G037082F01AtanP3 = N3.frac (3158541447180367261506550615795199286889860239329328191249) (((1 * 2 ^ 210 : Nat) : Int)) := root158SharedFracBridge_cdc1597b6c580ec9
  have hBridge3 : q11EdgeS003G037082F01AtanDown = N3.frac (-3830432057) (34359738368) := rfl
  have hInt4 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-3830432057 : Int) * (-3830432057 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (14672209743293251249 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS003G037082F01AtanDown * q11EdgeS003G037082F01AtanDown) = N3.frac (14672209743293251249) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G037082F01AtanDown ^ 2) = (q11EdgeS003G037082F01AtanDown * q11EdgeS003G037082F01AtanDown) := pow_two q11EdgeS003G037082F01AtanDown
  have hBridge10 : (q11EdgeS003G037082F01AtanDown ^ 2) = N3.frac (14672209743293251249) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3158541447180367261506550615795199286889860239329328191249 : Int) * (14672209743293251249 : Int) * (((1 * 2 ^ 280 : Nat) : Int) : Int) = (46342782595915350636998551031108478259495720890480441713906909553421680120001 : Int) * ((1 * 2 ^ 210 : Nat) : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G037082F01AtanP3 * (q11EdgeS003G037082F01AtanDown ^ 2)) = N3.frac (46342782595915350636998551031108478259495720890480441713906909553421680120001) (((1 * 2 ^ 280 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (46342782595915350636998551031108478259495720890480441713906909553421680120001 : Int) * ((1 * 2 ^ 280 : Nat) : Int) = (46342782595915350636998551031108478259495720890480441713906909553421680120001 : Int) * ((1 * 2 ^ 280 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G037082F01AtanP3 * (q11EdgeS003G037082F01AtanDown ^ 2)) = q11EdgeS003G037082F01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G037082F01AtanDown ^ 2) 3 q11EdgeS003G037082F01AtanP3 q11EdgeS003G037082F01AtanP4 q11EdgeS003G037082F01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_407ee652d9090c04 : q11EdgeS003G037082F01AtanP5 = N3.frac (679951026335110118497819035588085281509939597420202239127017358687408255940379021288611763131249) (((1 * 2 ^ 350 : Nat) : Int)) := by simp only [q11EdgeS003G037082F01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G037082F01AtanP5_exact : (q11EdgeS003G037082F01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G037082F01AtanP5 := by
  have hBridge1 : q11EdgeS003G037082F01AtanP5 = N3.frac (679951026335110118497819035588085281509939597420202239127017358687408255940379021288611763131249) (((1 * 2 ^ 350 : Nat) : Int)) := root158SharedFracBridge_407ee652d9090c04
  have hBridge2 : q11EdgeS003G037082F01AtanP4 = N3.frac (46342782595915350636998551031108478259495720890480441713906909553421680120001) (((1 * 2 ^ 280 : Nat) : Int)) := root158SharedFracBridge_71d656e94e0d6478
  have hBridge3 : q11EdgeS003G037082F01AtanDown = N3.frac (-3830432057) (34359738368) := rfl
  have hInt4 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-3830432057 : Int) * (-3830432057 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (14672209743293251249 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS003G037082F01AtanDown * q11EdgeS003G037082F01AtanDown) = N3.frac (14672209743293251249) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G037082F01AtanDown ^ 2) = (q11EdgeS003G037082F01AtanDown * q11EdgeS003G037082F01AtanDown) := pow_two q11EdgeS003G037082F01AtanDown
  have hBridge10 : (q11EdgeS003G037082F01AtanDown ^ 2) = N3.frac (14672209743293251249) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (46342782595915350636998551031108478259495720890480441713906909553421680120001 : Int) * (14672209743293251249 : Int) * (((1 * 2 ^ 350 : Nat) : Int) : Int) = (679951026335110118497819035588085281509939597420202239127017358687408255940379021288611763131249 : Int) * ((1 * 2 ^ 280 : Nat) : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G037082F01AtanP4 * (q11EdgeS003G037082F01AtanDown ^ 2)) = N3.frac (679951026335110118497819035588085281509939597420202239127017358687408255940379021288611763131249) (((1 * 2 ^ 350 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (679951026335110118497819035588085281509939597420202239127017358687408255940379021288611763131249 : Int) * ((1 * 2 ^ 350 : Nat) : Int) = (679951026335110118497819035588085281509939597420202239127017358687408255940379021288611763131249 : Int) * ((1 * 2 ^ 350 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G037082F01AtanP4 * (q11EdgeS003G037082F01AtanDown ^ 2)) = q11EdgeS003G037082F01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G037082F01AtanDown ^ 2) 4 q11EdgeS003G037082F01AtanP4 q11EdgeS003G037082F01AtanP5 q11EdgeS003G037082F01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_e0b44ec4a0d6537e : q11EdgeS003G037082F01AtanP6 = N3.frac (9976384073556248751333187913008392038047214970931495350807871389120111614306830174891001743485002754573337920180001) (((1 * 2 ^ 420 : Nat) : Int)) := by simp only [q11EdgeS003G037082F01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G037082F01AtanP6_exact : (q11EdgeS003G037082F01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G037082F01AtanP6 := by
  have hBridge1 : q11EdgeS003G037082F01AtanP6 = N3.frac (9976384073556248751333187913008392038047214970931495350807871389120111614306830174891001743485002754573337920180001) (((1 * 2 ^ 420 : Nat) : Int)) := root158SharedFracBridge_e0b44ec4a0d6537e
  have hBridge2 : q11EdgeS003G037082F01AtanP5 = N3.frac (679951026335110118497819035588085281509939597420202239127017358687408255940379021288611763131249) (((1 * 2 ^ 350 : Nat) : Int)) := root158SharedFracBridge_407ee652d9090c04
  have hBridge3 : q11EdgeS003G037082F01AtanDown = N3.frac (-3830432057) (34359738368) := rfl
  have hInt4 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-3830432057 : Int) * (-3830432057 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (14672209743293251249 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS003G037082F01AtanDown * q11EdgeS003G037082F01AtanDown) = N3.frac (14672209743293251249) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G037082F01AtanDown ^ 2) = (q11EdgeS003G037082F01AtanDown * q11EdgeS003G037082F01AtanDown) := pow_two q11EdgeS003G037082F01AtanDown
  have hBridge10 : (q11EdgeS003G037082F01AtanDown ^ 2) = N3.frac (14672209743293251249) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 420 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 420 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (679951026335110118497819035588085281509939597420202239127017358687408255940379021288611763131249 : Int) * (14672209743293251249 : Int) * (((1 * 2 ^ 420 : Nat) : Int) : Int) = (9976384073556248751333187913008392038047214970931495350807871389120111614306830174891001743485002754573337920180001 : Int) * ((1 * 2 ^ 350 : Nat) : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G037082F01AtanP5 * (q11EdgeS003G037082F01AtanDown ^ 2)) = N3.frac (9976384073556248751333187913008392038047214970931495350807871389120111614306830174891001743485002754573337920180001) (((1 * 2 ^ 420 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 420 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 420 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 420 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 420 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9976384073556248751333187913008392038047214970931495350807871389120111614306830174891001743485002754573337920180001 : Int) * ((1 * 2 ^ 420 : Nat) : Int) = (9976384073556248751333187913008392038047214970931495350807871389120111614306830174891001743485002754573337920180001 : Int) * ((1 * 2 ^ 420 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G037082F01AtanP5 * (q11EdgeS003G037082F01AtanDown ^ 2)) = q11EdgeS003G037082F01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G037082F01AtanDown ^ 2) 5 q11EdgeS003G037082F01AtanP5 q11EdgeS003G037082F01AtanP6 q11EdgeS003G037082F01AtanP5_exact hBridge19
def q11EdgeS003G037082F01AtanSeries : QI := ⟨((-465267839937397139856984921497615834621678492031896083888256020758240185894038319975047565743115345480687579597760959267031607009810208385953 : Rat) / (45045 * 2 ^ 455)), ((-465267839933320827735090579614339113464458415635139223165191598257344750401478407780071439046008117690458208028030644213082436632961865356383 : Rat) / (45045 * 2 ^ 455))⟩
def q11EdgeS003G037082F01AtanShifted : QI := ⟨((53537680101907744305837675503472805898195165724210563596767573716567834123702162291857226838121740777163819940110002521484144878126402806350481228644700207 : Rat) / (4295825958251953125 * 2 ^ 455)), ((53537680102296491724267612596183872900274882871455354891919677610275916079712706311235092845046621587999067952162261383548927460409559543271230218643746769 : Rat) / (4295825958251953125 * 2 ^ 455))⟩
def q11EdgeS003G037082F01AtanPositive : QI := ⟨((574252592422551739936207370945008710574534070574916757668952032030611025993274805498709682925214495712470349823795675508656826277429238158487849568234328111 : Rat) / (4295825958251953125 * 2 ^ 455)), ((574252592422940487356635626539666531262209142392957152250844844853283966471342217561428118801101047022342968189815309847447960653276497677697176813260287953 : Rat) / (4295825958251953125 * 2 ^ 455))⟩
def q11EdgeS003G037082F01AtanValue : QI := ⟨((1579821740213 : Rat) / 1099511627776), ((1579821740215 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_068db505c0ad5cdb : q11EdgeS003G037082F01AtanSeries.lo = N3.frac (-465267839937397139856984921497615834621678492031896083888256020758240185894038319975047565743115345480687579597760959267031607009810208385953) (((45045 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS003G037082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e13695ea5c59a126 : q11EdgeS003G037082F01AtanSeries.hi = N3.frac (-465267839933320827735090579614339113464458415635139223165191598257344750401478407780071439046008117690458208028030644213082436632961865356383) (((45045 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS003G037082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G037082F01AtanSeries_exact : atser q11EdgeS003G037082F01AtanRatio = q11EdgeS003G037082F01AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G037082F01AtanRatio q11EdgeS003G037082F01AtanDown q11EdgeS003G037082F01AtanUp q11EdgeS003G037082F01AtanH0 q11EdgeS003G037082F01AtanP6 q11EdgeS003G037082F01AtanSeries
    q11EdgeS003G037082F01AtanDown_exact q11EdgeS003G037082F01AtanUp_exact q11EdgeS003G037082F01AtanH0_exact q11EdgeS003G037082F01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G037082F01AtanDown = N3.frac (-3830432057) (34359738368) := rfl
  have hBridge5 : q11EdgeS003G037082F01AtanUp = N3.frac (-122573825823) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G037082F01AtanH0 = N3.frac (7914294781697468600319936738335907795668746856190500705801704825918199541136467055854156094841040165075882997) (((3465 * 2 ^ 350 : Nat) : Int)) := root158SharedFracBridge_2d163eb34dc219e5
  have hBridge7 : q11EdgeS003G037082F01AtanP6 = N3.frac (9976384073556248751333187913008392038047214970931495350807871389120111614306830174891001743485002754573337920180001) (((1 * 2 ^ 420 : Nat) : Int)) := root158SharedFracBridge_e0b44ec4a0d6537e
  have hInt8 : 0 < (34359738368 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34359738367 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-3830432057 : Int) * 1 < (0 : Int) * 34359738368 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3830432056 rfl
  have hBridge11 : q11EdgeS003G037082F01AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 385 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 385 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-3830432057 : Int) * (7914294781697468600319936738335907795668746856190500705801704825918199541136467055854156094841040165075882997 : Int) * (((3465 * 2 ^ 385 : Nat) : Int) : Int) = (-30315168440361800602416406138733882054725773710970062802383976050448675982091813622468169022361052567531234069290034829 : Int) * 34359738368 * ((3465 * 2 ^ 350 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G037082F01AtanDown * q11EdgeS003G037082F01AtanH0) = N3.frac (-30315168440361800602416406138733882054725773710970062802383976050448675982091813622468169022361052567531234069290034829) (((3465 * 2 ^ 385 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS003G037082F01AtanDown) = N3.frac (3830432057) (34359738368) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-3830432057) (34359738368))
  have hInt18 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 420 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 420 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (3830432057 : Int) * (9976384073556248751333187913008392038047214970931495350807871389120111614306830174891001743485002754573337920180001 : Int) * (((1 * 2 ^ 455 : Nat) : Int) : Int) = (38213861368294101209772864469992272172559615904226322942680931416818796550858902135957409559087845449851016926951183040692057 : Int) * 34359738368 * ((1 * 2 ^ 420 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS003G037082F01AtanDown) * q11EdgeS003G037082F01AtanP6) = N3.frac (38213861368294101209772864469992272172559615904226322942680931416818796550858902135957409559087845449851016926951183040692057) (((1 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (38213861368294101209772864469992272172559615904226322942680931416818796550858902135957409559087845449851016926951183040692057 : Int) * 1 * (((13 * 2 ^ 455 : Nat) : Int) : Int) = (38213861368294101209772864469992272172559615904226322942680931416818796550858902135957409559087845449851016926951183040692057 : Int) * ((1 * 2 ^ 455 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS003G037082F01AtanDown) * q11EdgeS003G037082F01AtanP6) / (13 : Rat)) = N3.frac (38213861368294101209772864469992272172559615904226322942680931416818796550858902135957409559087845449851016926951183040692057) (((13 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 385 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 385 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-30315168440361800602416406138733882054725773710970062802383976050448675982091813622468169022361052567531234069290034829 : Int) * ((13 * 2 ^ 455 : Nat) : Int) - (38213861368294101209772864469992272172559615904226322942680931416818796550858902135957409559087845449851016926951183040692057 : Int) * ((3465 * 2 ^ 385 : Nat) : Int)) * (((45045 * 2 ^ 455 : Nat) : Int) : Int) = (-465267839937397139856984921497615834621678492031896083888256020758240185894038319975047565743115345480687579597760959267031607009810208385953 : Int) * ((3465 * 2 ^ 385 : Nat) : Int) * ((13 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS003G037082F01AtanDown * q11EdgeS003G037082F01AtanH0) - (((-q11EdgeS003G037082F01AtanDown) * q11EdgeS003G037082F01AtanP6) / (13 : Rat))) = N3.frac (-465267839937397139856984921497615834621678492031896083888256020758240185894038319975047565743115345480687579597760959267031607009810208385953) (((45045 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 385 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 385 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-30315168440361800602416406138733882054725773710970062802383976050448675982091813622468169022361052567531234069290034829 : Int) * ((13 * 2 ^ 455 : Nat) : Int) + (38213861368294101209772864469992272172559615904226322942680931416818796550858902135957409559087845449851016926951183040692057 : Int) * ((3465 * 2 ^ 385 : Nat) : Int)) * (((45045 * 2 ^ 455 : Nat) : Int) : Int) = (-465267839937132317797702643376232108670901445585740245750039732340247407039319765714950113551313160632443100828793491719727835311338212430943 : Int) * ((3465 * 2 ^ 385 : Nat) : Int) * ((13 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS003G037082F01AtanDown * q11EdgeS003G037082F01AtanH0) + (((-q11EdgeS003G037082F01AtanDown) * q11EdgeS003G037082F01AtanP6) / (13 : Rat))) = N3.frac (-465267839937132317797702643376232108670901445585740245750039732340247407039319765714950113551313160632443100828793491719727835311338212430943) (((45045 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-122573825823 : Int) * 34359738368 - (-3830432057 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 34359738368 := rfl
  have hBridge44 : (q11EdgeS003G037082F01AtanUp - q11EdgeS003G037082F01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((45045 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-465267839937132317797702643376232108670901445585740245750039732340247407039319765714950113551313160632443100828793491719727835311338212430943 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 455 : Nat) : Int)) * (((45045 * 2 ^ 455 : Nat) : Int) : Int) = (-465267839933320827735090579614339113464458415635139223165191598257344750401478407780071439046008117690458208028030644213082436632961865356383 : Int) * ((45045 * 2 ^ 455 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS003G037082F01AtanDown * q11EdgeS003G037082F01AtanH0) + (((-q11EdgeS003G037082F01AtanDown) * q11EdgeS003G037082F01AtanP6) / (13 : Rat))) + (q11EdgeS003G037082F01AtanUp - q11EdgeS003G037082F01AtanDown)) = N3.frac (-465267839933320827735090579614339113464458415635139223165191598257344750401478407780071439046008117690458208028030644213082436632961865356383) (((45045 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS003G037082F01AtanSeries.lo = N3.frac (-465267839937397139856984921497615834621678492031896083888256020758240185894038319975047565743115345480687579597760959267031607009810208385953) (((45045 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_068db505c0ad5cdb
  have hBridge53 : q11EdgeS003G037082F01AtanSeries.hi = N3.frac (-465267839933320827735090579614339113464458415635139223165191598257344750401478407780071439046008117690458208028030644213082436632961865356383) (((45045 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_e13695ea5c59a126
  have hInt54 : (((45045 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-465267839937397139856984921497615834621678492031896083888256020758240185894038319975047565743115345480687579597760959267031607009810208385953 : Int) * ((45045 * 2 ^ 455 : Nat) : Int) = (-465267839937397139856984921497615834621678492031896083888256020758240185894038319975047565743115345480687579597760959267031607009810208385953 : Int) * ((45045 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS003G037082F01AtanDown * q11EdgeS003G037082F01AtanH0) - (((-q11EdgeS003G037082F01AtanDown) * q11EdgeS003G037082F01AtanP6) / (13 : Rat))) = q11EdgeS003G037082F01AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-465267839933320827735090579614339113464458415635139223165191598257344750401478407780071439046008117690458208028030644213082436632961865356383 : Int) * ((45045 * 2 ^ 455 : Nat) : Int) = (-465267839933320827735090579614339113464458415635139223165191598257344750401478407780071439046008117690458208028030644213082436632961865356383 : Int) * ((45045 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS003G037082F01AtanDown * q11EdgeS003G037082F01AtanH0) + (((-q11EdgeS003G037082F01AtanDown) * q11EdgeS003G037082F01AtanP6) / (13 : Rat))) + (q11EdgeS003G037082F01AtanUp - q11EdgeS003G037082F01AtanDown)) = q11EdgeS003G037082F01AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_5b24c9d64e20e696 : q11EdgeS003G037082F01AtanShifted.lo = N3.frac (53537680101907744305837675503472805898195165724210563596767573716567834123702162291857226838121740777163819940110002521484144878126402806350481228644700207) (((4295825958251953125 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS003G037082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_38607a039bfa37fe : q11EdgeS003G037082F01AtanShifted.hi = N3.frac (53537680102296491724267612596183872900274882871455354891919677610275916079712706311235092845046621587999067952162261383548927460409559543271230218643746769) (((4295825958251953125 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS003G037082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G037082F01AtanShifted_exact : atanS q11EdgeS003G037082F01AtanReduced = q11EdgeS003G037082F01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G037082F01AtanReduced q11EdgeS003G037082F01AtanRatio q11EdgeS003G037082F01AtanIndex q11EdgeS003G037082F01AtanSeries q11EdgeS003G037082F01AtanShifted
    q11EdgeS003G037082F01AtanIndex_exact q11EdgeS003G037082F01AtanRatio_exact q11EdgeS003G037082F01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G037082F01AtanSeries.lo = N3.frac (-465267839937397139856984921497615834621678492031896083888256020758240185894038319975047565743115345480687579597760959267031607009810208385953) (((45045 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_068db505c0ad5cdb
  have hBridge9 : q11EdgeS003G037082F01AtanSeries.hi = N3.frac (-465267839933320827735090579614339113464458415635139223165191598257344750401478407780071439046008117690458208028030644213082436632961865356383) (((45045 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_e13695ea5c59a126
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 455 : Nat) : Int) + (-465267839937397139856984921497615834621678492031896083888256020758240185894038319975047565743115345480687579597760959267031607009810208385953 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 455 : Nat) : Int) : Int) = (53537680101907744305837675503472805898195165724210563596767573716567834123702162291857226838121740777163819940110002521484144878126402806350481228644700207 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS003G037082F01AtanSeries.lo) = N3.frac (53537680101907744305837675503472805898195165724210563596767573716567834123702162291857226838121740777163819940110002521484144878126402806350481228644700207) (((4295825958251953125 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 455 : Nat) : Int) + (-465267839933320827735090579614339113464458415635139223165191598257344750401478407780071439046008117690458208028030644213082436632961865356383 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 455 : Nat) : Int) : Int) = (53537680102296491724267612596183872900274882871455354891919677610275916079712706311235092845046621587999067952162261383548927460409559543271230218643746769 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS003G037082F01AtanSeries.hi) = N3.frac (53537680102296491724267612596183872900274882871455354891919677610275916079712706311235092845046621587999067952162261383548927460409559543271230218643746769) (((4295825958251953125 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G037082F01AtanShifted.lo = N3.frac (53537680101907744305837675503472805898195165724210563596767573716567834123702162291857226838121740777163819940110002521484144878126402806350481228644700207) (((4295825958251953125 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_5b24c9d64e20e696
  have hBridge21 : q11EdgeS003G037082F01AtanShifted.hi = N3.frac (53537680102296491724267612596183872900274882871455354891919677610275916079712706311235092845046621587999067952162261383548927460409559543271230218643746769) (((4295825958251953125 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_38607a039bfa37fe
  have hInt22 : (((4295825958251953125 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (53537680101907744305837675503472805898195165724210563596767573716567834123702162291857226838121740777163819940110002521484144878126402806350481228644700207 : Int) * ((4295825958251953125 * 2 ^ 455 : Nat) : Int) = (53537680101907744305837675503472805898195165724210563596767573716567834123702162291857226838121740777163819940110002521484144878126402806350481228644700207 : Int) * ((4295825958251953125 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS003G037082F01AtanSeries.lo) = q11EdgeS003G037082F01AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (53537680102296491724267612596183872900274882871455354891919677610275916079712706311235092845046621587999067952162261383548927460409559543271230218643746769 : Int) * ((4295825958251953125 * 2 ^ 455 : Nat) : Int) = (53537680102296491724267612596183872900274882871455354891919677610275916079712706311235092845046621587999067952162261383548927460409559543271230218643746769 : Int) * ((4295825958251953125 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS003G037082F01AtanSeries.hi) = q11EdgeS003G037082F01AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G037082F01AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_d4c86111e26e44eb : q11EdgeS003G037082F01AtanPositive.lo = N3.frac (574252592422551739936207370945008710574534070574916757668952032030611025993274805498709682925214495712470349823795675508656826277429238158487849568234328111) (((4295825958251953125 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS003G037082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_34f5f6ec99a31c71 : q11EdgeS003G037082F01AtanPositive.hi = N3.frac (574252592422940487356635626539666531262209142392957152250844844853283966471342217561428118801101047022342968189815309847447960653276497677697176813260287953) (((4295825958251953125 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS003G037082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G037082F01AtanPositive_exact : atanP q11EdgeS003G037082F01AtanMagnitude = q11EdgeS003G037082F01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G037082F01AtanMagnitude q11EdgeS003G037082F01AtanReduced q11EdgeS003G037082F01AtanShifted q11EdgeS003G037082F01AtanPositive
    q11EdgeS003G037082F01AtanReduced_exact q11EdgeS003G037082F01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G037082F01AtanMagnitude = N3.frac (19902325041057201349501) (2682114490150000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (2682114490150000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2682114490149999999999 rfl
  have hInt7 : (1 : Int) * 2682114490150000000000 < (19902325041057201349501 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17220210550907201349500 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G037082F01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G037082F01AtanShifted.lo = N3.frac (53537680101907744305837675503472805898195165724210563596767573716567834123702162291857226838121740777163819940110002521484144878126402806350481228644700207) (((4295825958251953125 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_5b24c9d64e20e696
  have hBridge24 : q11EdgeS003G037082F01AtanShifted.hi = N3.frac (53537680102296491724267612596183872900274882871455354891919677610275916079712706311235092845046621587999067952162261383548927460409559543271230218643746769) (((4295825958251953125 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_38607a039bfa37fe
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 455 : Nat) : Int) - (53537680102296491724267612596183872900274882871455354891919677610275916079712706311235092845046621587999067952162261383548927460409559543271230218643746769 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 455 : Nat) : Int) : Int) = (574252592422551739936207370945008710574534070574916757668952032030611025993274805498709682925214495712470349823795675508656826277429238158487849568234328111 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G037082F01AtanShifted.hi) = N3.frac (574252592422551739936207370945008710574534070574916757668952032030611025993274805498709682925214495712470349823795675508656826277429238158487849568234328111) (((4295825958251953125 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 455 : Nat) : Int) - (53537680101907744305837675503472805898195165724210563596767573716567834123702162291857226838121740777163819940110002521484144878126402806350481228644700207 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 455 : Nat) : Int) : Int) = (574252592422940487356635626539666531262209142392957152250844844853283966471342217561428118801101047022342968189815309847447960653276497677697176813260287953 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G037082F01AtanShifted.lo) = N3.frac (574252592422940487356635626539666531262209142392957152250844844853283966471342217561428118801101047022342968189815309847447960653276497677697176813260287953) (((4295825958251953125 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G037082F01AtanPositive.lo = N3.frac (574252592422551739936207370945008710574534070574916757668952032030611025993274805498709682925214495712470349823795675508656826277429238158487849568234328111) (((4295825958251953125 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_d4c86111e26e44eb
  have hBridge46 : q11EdgeS003G037082F01AtanPositive.hi = N3.frac (574252592422940487356635626539666531262209142392957152250844844853283966471342217561428118801101047022342968189815309847447960653276497677697176813260287953) (((4295825958251953125 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_34f5f6ec99a31c71
  have hInt47 : (((4295825958251953125 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (574252592422551739936207370945008710574534070574916757668952032030611025993274805498709682925214495712470349823795675508656826277429238158487849568234328111 : Int) * ((4295825958251953125 * 2 ^ 455 : Nat) : Int) = (574252592422551739936207370945008710574534070574916757668952032030611025993274805498709682925214495712470349823795675508656826277429238158487849568234328111 : Int) * ((4295825958251953125 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G037082F01AtanShifted.hi) = q11EdgeS003G037082F01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (574252592422940487356635626539666531262209142392957152250844844853283966471342217561428118801101047022342968189815309847447960653276497677697176813260287953 : Int) * ((4295825958251953125 * 2 ^ 455 : Nat) : Int) = (574252592422940487356635626539666531262209142392957152250844844853283966471342217561428118801101047022342968189815309847447960653276497677697176813260287953 : Int) * ((4295825958251953125 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G037082F01AtanShifted.lo) = q11EdgeS003G037082F01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G037082F01AtanValue_exact : atanI q11EdgeS003G037082F01AtanArgument = q11EdgeS003G037082F01AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G037082F01AtanArgument q11EdgeS003G037082F01AtanMagnitude q11EdgeS003G037082F01AtanPositive q11EdgeS003G037082F01AtanValue
    q11EdgeS003G037082F01AtanMagnitude_exact q11EdgeS003G037082F01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G037082F01AtanArgument = N3.frac (19902325041057201349501) (2682114490150000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (2682114490150000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2682114490149999999999 rfl
  have hInt7 : (0 : Int) * 2682114490150000000000 ≤ (19902325041057201349501 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19902325041057201349501 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G037082F01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G037082F01AtanPositive.lo = N3.frac (574252592422551739936207370945008710574534070574916757668952032030611025993274805498709682925214495712470349823795675508656826277429238158487849568234328111) (((4295825958251953125 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_d4c86111e26e44eb
  have hBridge10 : q11EdgeS003G037082F01AtanPositive.hi = N3.frac (574252592422940487356635626539666531262209142392957152250844844853283966471342217561428118801101047022342968189815309847447960653276497677697176813260287953) (((4295825958251953125 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_34f5f6ec99a31c71
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 455) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1579821740213 : Int) * ((4295825958251953125 * 2 ^ 455 : Nat) : Int) ≤ (574252592422551739936207370945008710574534070574916757668952032030611025993274805498709682925214495712470349823795675508656826277429238158487849568234328111 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 36619620175455434586432008726978297283950172444676798278540608531095985831564155932440600728133016242819740725409117620461584406602421487144883527285211136 rfl
  have hInt13 : (574252592422551739936207370945008710574534070574916757668952032030611025993274805498709682925214495712470349823795675508656826277429238158487849568234328111 : Int) * 1099511627776 < ((1579821740213 : Int)+1) * ((4295825958251953125 * 2 ^ 455 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 363044080213895302532638925432142360064191613348294906132833000137017987960769943875033470065342079102450617987411438837254066598780234512855116472714788863 rfl
  have hBridge14 : (rdn q11EdgeS003G037082F01AtanPositive.lo) = N3.frac (1579821740213) 1099511627776 := root129_rdn_cert (1579821740213 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 455) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1579821740215 : Int)-1) * ((4295825958251953125 * 2 ^ 455 : Nat) : Int) < (574252592422940487356635626539666531262209142392957152250844844853283966471342217561428118801101047022342968189815309847447960653276497677697176813260287953 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 64388228814897041373760348602203555567106315910002655679577024171241875778515289585664867759645519731030899833134178828116026515778305147503588781512982527 rfl
  have hInt17 : (574252592422940487356635626539666531262209142392957152250844844853283966471342217561428118801101047022342968189815309847447960653276497677697176813260287953 : Int) * 1099511627776 ≤ (1579821740215 : Int) * ((4295825958251953125 * 2 ^ 455 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 335275471574453695745310585556917101781035469882969048731796584496872098013818810221809203033829575614239458879686377629599624489604350852496411218487017472 rfl
  have hBridge18 : (rup q11EdgeS003G037082F01AtanPositive.hi) = N3.frac (1579821740215) 1099511627776 := root129_rup_cert (1579821740215 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G037082F01AtanValue.lo = N3.frac (1579821740213) (1099511627776) := rfl
  have hBridge20 : q11EdgeS003G037082F01AtanValue.hi = N3.frac (1579821740215) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1579821740213 : Int) * 1099511627776 = (1579821740213 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G037082F01AtanPositive.lo) = q11EdgeS003G037082F01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1579821740215 : Int) * 1099511627776 = (1579821740215 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G037082F01AtanPositive.hi) = q11EdgeS003G037082F01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G037082F01 : EV := ⟨⟨((1100734019067 : Rat) / 549755813888), ((550367009535 : Rat) / 274877906944)⟩, ⟨((2940048461157 : Rat) / 2199023255552), ((2940048461159 : Rat) / 2199023255552)⟩, ⟨((1579821740213 : Rat) / 1099511627776), ((1579821740215 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS003G037082F01AtU_exact : edge q11EdgeS003G037082F01U q11EdgeS003G037082Y = q11EdgeS003G037082F01 := by
  refine q11Edge082_exact q11EdgeS003G037082F01U q11EdgeS003G037082Y q11EdgeS003G037082F01LogArgument q11EdgeS003G037082F01AtanArgument q11EdgeS003G037082F01LogValue q11EdgeS003G037082F01AtanValue q11EdgeS003G037082F01
    q11EdgeS003G037082F01LogArgument_exact q11EdgeS003G037082F01AtanArgument_exact q11EdgeS003G037082F01LogValue_exact q11EdgeS003G037082F01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G037082F01U = N3.frac (19902325041057201349501) (5274355490485406245000) := rfl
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
  have hInt18 : (0 : Int) * 5274355490485406245000 ≤ (19902325041057201349501 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19902325041057201349501 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G037082F01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1054871098097081249 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1054871098097081248 rfl
  have hInt22 : (0 : Int) * 1054871098097081249 ≤ (536422898030000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 536422898030000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G037082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G037082F01LogValue.lo = N3.frac (2940048461157) (1099511627776) := rfl
  have hBridge25 : q11EdgeS003G037082F01LogValue.hi = N3.frac (2940048461159) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (2940048461157 : Int) * (2199023255552 : Int) = (2940048461157 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G037082F01LogValue.lo) = N3.frac (2940048461157) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (2940048461159 : Int) * (2199023255552 : Int) = (2940048461159 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G037082F01LogValue.hi) = N3.frac (2940048461159) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G037082F01AtanValue.lo = N3.frac (1579821740213) (1099511627776) := rfl
  have hBridge37 : q11EdgeS003G037082F01AtanValue.hi = N3.frac (1579821740215) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((2940048461157 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (741025205605 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G037082F01LogValue.lo) - (1 : Rat)) = N3.frac (741025205605) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5274355490485406245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2319686076325156760325034344448000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (19902325041057201349501 : Int) * (741025205605 : Int) * (2319686076325156760325034344448000 : Int) = (2949624901113390539315972397830621 : Int) * 5274355490485406245000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS003G037082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G037082F01LogValue.lo) - (1 : Rat))) = N3.frac (2949624901113390539315972397830621) (2319686076325156760325034344448000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1054871098097081249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (9061273735645143595019665408 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (536422898030000000 : Int) * (1579821740213 : Int) * (9061273735645143595019665408 : Int) = (6620723095748869136565546875 : Int) * 1054871098097081249 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS003G037082Y * q11EdgeS003G037082F01AtanValue.lo) = N3.frac (6620723095748869136565546875) (9061273735645143595019665408) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2319686076325156760325034344448000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (9061273735645143595019665408 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (2319686076325156760325034344448000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((2949624901113390539315972397830621 : Int) * 9061273735645143595019665408 + (6620723095748869136565546875 : Int) * 2319686076325156760325034344448000) * (2319686076325156760325034344448000 : Int) = (4644530013625101038276752397830621 : Int) * 2319686076325156760325034344448000 * 9061273735645143595019665408 := rfl
  have hBridge57 : ((q11EdgeS003G037082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G037082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS003G037082Y * q11EdgeS003G037082F01AtanValue.lo)) = N3.frac (4644530013625101038276752397830621) (2319686076325156760325034344448000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((2940048461159 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (741025205607 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G037082F01LogValue.hi) - (1 : Rat)) = N3.frac (741025205607) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5274355490485406245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (11598430381625783801625171722240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (19902325041057201349501 : Int) * (741025205607 : Int) * (11598430381625783801625171722240000 : Int) = (14748124505606757346661976391852107 : Int) * 5274355490485406245000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS003G037082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G037082F01LogValue.hi) - (1 : Rat))) = N3.frac (14748124505606757346661976391852107) (11598430381625783801625171722240000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1054871098097081249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (9061273735645143595019665408 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (536422898030000000 : Int) * (1579821740215 : Int) * (9061273735645143595019665408 : Int) = (6620723095757250744347265625 : Int) * 1054871098097081249 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS003G037082Y * q11EdgeS003G037082F01AtanValue.hi) = N3.frac (6620723095757250744347265625) (9061273735645143595019665408) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (11598430381625783801625171722240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (9061273735645143595019665408 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (11598430381625783801625171722240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((14748124505606757346661976391852107 : Int) * 9061273735645143595019665408 + (6620723095757250744347265625 : Int) * 11598430381625783801625171722240000) * (11598430381625783801625171722240000 : Int) = (23222650068176038299426476391852107 : Int) * 11598430381625783801625171722240000 * 9061273735645143595019665408 := rfl
  have hBridge77 : ((q11EdgeS003G037082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G037082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS003G037082Y * q11EdgeS003G037082F01AtanValue.hi)) = N3.frac (23222650068176038299426476391852107) (11598430381625783801625171722240000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2319686076325156760325034344448000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (2201468038134 : Int) * 2319686076325156760325034344448000 ≤ (4644530013625101038276752397830621 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1123263785379104479547871666896896 rfl
  have hInt80 : (4644530013625101038276752397830621 : Int) * 1099511627776 < ((2201468038134 : Int)+1) * 2319686076325156760325034344448000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1196422290946052280777162677551103 rfl
  have hBridge81 : (rdn ((q11EdgeS003G037082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G037082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS003G037082Y * q11EdgeS003G037082F01AtanValue.lo))) = N3.frac (2201468038134) 1099511627776 := root129_rdn_cert (2201468038134 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (11598430381625783801625171722240000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((2201468038140 : Int)-1) * 11598430381625783801625171722240000 < (23222650068176038299426476391852107 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3185906899391993638672756513964031 rfl
  have hInt84 : (23222650068176038299426476391852107 : Int) * 1099511627776 ≤ (2201468038140 : Int) * 11598430381625783801625171722240000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8412523482233790162952415208275968 rfl
  have hBridge85 : (rup ((q11EdgeS003G037082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G037082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS003G037082Y * q11EdgeS003G037082F01AtanValue.hi))) = N3.frac (2201468038140) 1099511627776 := root129_rup_cert (2201468038140 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G037082F01.g.lo = N3.frac (1100734019067) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (2201468038134 : Int) * 549755813888 = (1100734019067 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G037082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G037082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS003G037082Y * q11EdgeS003G037082F01AtanValue.lo))) = q11EdgeS003G037082F01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G037082F01.g.hi = N3.frac (550367009535) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2201468038140 : Int) * 274877906944 = (550367009535 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G037082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G037082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS003G037082Y * q11EdgeS003G037082F01AtanValue.hi))) = q11EdgeS003G037082F01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G037082F01.l.lo = N3.frac (2940048461157) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (2940048461157 : Int) * 2199023255552 = (2940048461157 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G037082F01LogValue.lo) = q11EdgeS003G037082F01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G037082F01.l.hi = N3.frac (2940048461159) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (2940048461159 : Int) * 2199023255552 = (2940048461159 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G037082F01LogValue.hi) = q11EdgeS003G037082F01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G037082F01.a.lo = N3.frac (1579821740213) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1579821740213 : Int) * 1099511627776 = (1579821740213 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS003G037082F01AtanValue.lo = q11EdgeS003G037082F01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G037082F01.a.hi = N3.frac (1579821740215) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1579821740215 : Int) * 1099511627776 = (1579821740215 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS003G037082F01AtanValue.hi = q11EdgeS003G037082F01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G037082F01_exact : edge (q11EdgeS003G037082X + frequencyEdge 1) q11EdgeS003G037082Y = q11EdgeS003G037082F01 := by
  rw [q11EdgeS003G037082F01U_exact]
  exact q11EdgeS003G037082F01AtU_exact

end Li2Lean.P0.Q11Data
end
