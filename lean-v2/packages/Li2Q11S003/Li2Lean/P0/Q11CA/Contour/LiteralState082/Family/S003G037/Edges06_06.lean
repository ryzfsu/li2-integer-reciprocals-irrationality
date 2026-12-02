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
def q11EdgeS003G037082P06U : Rat := ((6716436314843685737001 : Rat) / 5274355490485406245000)
def q11EdgeS003G037082P06LogArgument : Rat := ((52304254909623624086929045331446920540474001 : Rat) / 27818825840013550286627689322685000025000000)
def q11EdgeS003G037082P06AtanArgument : Rat := ((6716436314843685737001 : Rat) / 2682114490150000000000)
theorem q11EdgeS003G037082P06U_exact : q11EdgeS003G037082X - pinnedEdge 6 = q11EdgeS003G037082P06U := by
  have hBridge1 : q11EdgeS003G037082X = N3.frac (11990791805329091982001) (5274355490485406245000) := rfl
  have hBridge2 : pinnedEdge 6 = N3.frac (32) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5274355490485406245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5274355490485406245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((11990791805329091982001 : Int) * 32 - (32 : Int) * 5274355490485406245000) * (5274355490485406245000 : Int) = (6716436314843685737001 : Int) * 5274355490485406245000 * 32 := rfl
  have hBridge7 : (q11EdgeS003G037082X - pinnedEdge 6) = N3.frac (6716436314843685737001) (5274355490485406245000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G037082P06U = N3.frac (6716436314843685737001) (5274355490485406245000) := rfl
  have hInt9 : (5274355490485406245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5274355490485406245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (6716436314843685737001 : Int) * 5274355490485406245000 = (6716436314843685737001 : Int) * 5274355490485406245000 := rfl
  have hBridge12 : (q11EdgeS003G037082X - pinnedEdge 6) = q11EdgeS003G037082P06U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G037082P06LogArgument_exact : q11EdgeS003G037082P06U ^ 2 + q11EdgeS003G037082Y ^ 2 = q11EdgeS003G037082P06LogArgument := by
  have hBridge1 : q11EdgeS003G037082P06U = N3.frac (6716436314843685737001) (5274355490485406245000) := rfl
  have hInt2 : (5274355490485406245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5274355490485406245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (27818825840013550286627689322685000025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (6716436314843685737001 : Int) * (6716436314843685737001 : Int) * (27818825840013550286627689322685000025000000 : Int) = (45110516771351029639906545331446920540474001 : Int) * 5274355490485406245000 * 5274355490485406245000 := rfl
  have hBridge6 : (q11EdgeS003G037082P06U * q11EdgeS003G037082P06U) = N3.frac (45110516771351029639906545331446920540474001) (27818825840013550286627689322685000025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G037082P06U ^ 2) = (q11EdgeS003G037082P06U * q11EdgeS003G037082P06U) := pow_two q11EdgeS003G037082P06U
  have hBridge8 : (q11EdgeS003G037082P06U ^ 2) = N3.frac (45110516771351029639906545331446920540474001) (27818825840013550286627689322685000025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((45110516771351029639906545331446920540474001 : Int) * 1112753033600542011465107572907400001 + (287749525530903777880900000000000000 : Int) * 27818825840013550286627689322685000025000000) * (27818825840013550286627689322685000025000000 : Int) = (52304254909623624086929045331446920540474001 : Int) * 27818825840013550286627689322685000025000000 * 1112753033600542011465107572907400001 := rfl
  have hBridge21 : ((q11EdgeS003G037082P06U ^ 2) + (q11EdgeS003G037082Y ^ 2)) = N3.frac (52304254909623624086929045331446920540474001) (27818825840013550286627689322685000025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G037082P06LogArgument = N3.frac (52304254909623624086929045331446920540474001) (27818825840013550286627689322685000025000000) := rfl
  have hInt23 : (27818825840013550286627689322685000025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (27818825840013550286627689322685000025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (52304254909623624086929045331446920540474001 : Int) * 27818825840013550286627689322685000025000000 = (52304254909623624086929045331446920540474001 : Int) * 27818825840013550286627689322685000025000000 := rfl
  have hBridge26 : ((q11EdgeS003G037082P06U ^ 2) + (q11EdgeS003G037082Y ^ 2)) = q11EdgeS003G037082P06LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G037082P06AtanArgument_exact : q11EdgeS003G037082P06U / q11EdgeS003G037082Y = q11EdgeS003G037082P06AtanArgument := by
  have hBridge1 : q11EdgeS003G037082P06U = N3.frac (6716436314843685737001) (5274355490485406245000) := rfl
  have hBridge2 : q11EdgeS003G037082Y = N3.frac (536422898030000000) (1054871098097081249) := rfl
  have hInt3 : (5274355490485406245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1054871098097081249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2682114490150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (536422898030000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (6716436314843685737001 : Int) * 1054871098097081249 * (2682114490150000000000 : Int) = (6716436314843685737001 : Int) * 5274355490485406245000 * (536422898030000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G037082P06U / q11EdgeS003G037082Y) = N3.frac (6716436314843685737001) (2682114490150000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G037082P06AtanArgument = N3.frac (6716436314843685737001) (2682114490150000000000) := rfl
  have hInt10 : (2682114490150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2682114490150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6716436314843685737001 : Int) * 2682114490150000000000 = (6716436314843685737001 : Int) * 2682114490150000000000 := rfl
  have hBridge13 : (q11EdgeS003G037082P06U / q11EdgeS003G037082Y) = q11EdgeS003G037082P06AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G037082P06LogK : Int := 1
def q11EdgeS003G037082P06LogDown : Rat := ((1033637019513 : Rat) / 1099511627776)
def q11EdgeS003G037082P06LogUp : Rat := ((516818509757 : Rat) / 549755813888)
def q11EdgeS003G037082P06LogY : Rat := ((-65874608263 : Rat) / 2133148647289)
theorem q11EdgeS003G037082P06LogK_exact : logRed q11EdgeS003G037082P06LogArgument = q11EdgeS003G037082P06LogK := by
  have hBridge1 : q11EdgeS003G037082P06LogArgument = N3.frac (52304254909623624086929045331446920540474001) (27818825840013550286627689322685000025000000) := rfl
  have hInt2 : (27818825840013550286627689322685000025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (6658175329643041912828131374455887060526001 : Int) * 52304254909623624086929045331446920540474001 + (-12518533372954440156987368050534943329141477 : Int) * 27818825840013550286627689322685000025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G037082P06LogArgument.num = (52304254909623624086929045331446920540474001 : Int) ∧ q11EdgeS003G037082P06LogArgument.den = (27818825840013550286627689322685000025000000 : Nat) := N3.canonical hInt2 (6658175329643041912828131374455887060526001) (-12518533372954440156987368050534943329141477) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 145 ≤ 52304254909623624086929045331446920540474001 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (52304254909623624086929045331446920540474001 : Nat) < 2 ^ (145 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 52304254909623624086929045331446920540474001 = 145 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 27818825840013550286627689322685000025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (27818825840013550286627689322685000025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 27818825840013550286627689322685000025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (27818825840013550286627689322685000025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (55637651680027100573255378645370000050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (52304254909623624086929045331446920540474001 : Int) * 1 * (55637651680027100573255378645370000050000000 : Int) = (52304254909623624086929045331446920540474001 : Int) * 27818825840013550286627689322685000025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS003G037082P06LogArgument / pow2z (1 : Int)) = N3.frac (52304254909623624086929045331446920540474001) (55637651680027100573255378645370000050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (55637651680027100573255378645370000050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 55637651680027100573255378645370000049999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (52304254909623624086929045331446920540474001 : Int) * 3 ≤ (4 : Int) * 55637651680027100573255378645370000050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 65637841991237530032234378587139238578577997 rfl
  have hBridge42 : (q11EdgeS003G037082P06LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (55637651680027100573255378645370000050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 55637651680027100573255378645370000049999999 rfl
  have hInt45 : (2 : Int) * 55637651680027100573255378645370000050000000 ≤ (52304254909623624086929045331446920540474001 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 45637461368816671114276378703600761521422003 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G037082P06LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (145 : Int) - 144 = 1 := rfl
  have he : (Nat.log2 q11EdgeS003G037082P06LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G037082P06LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 52304254909623624086929045331446920540474001 : Int) - (Nat.log2 27818825840013550286627689322685000025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G037082P06LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS003G037082P06LogDown_exact : rdn (q11EdgeS003G037082P06LogArgument / pow2z q11EdgeS003G037082P06LogK) = q11EdgeS003G037082P06LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G037082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS003G037082P06LogK]
  have hBridge8 : pow2z q11EdgeS003G037082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G037082P06LogArgument = N3.frac (52304254909623624086929045331446920540474001) (27818825840013550286627689322685000025000000) := rfl
  have hInt10 : (27818825840013550286627689322685000025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (55637651680027100573255378645370000050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (52304254909623624086929045331446920540474001 : Int) * 1 * (55637651680027100573255378645370000050000000 : Int) = (52304254909623624086929045331446920540474001 : Int) * 27818825840013550286627689322685000025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS003G037082P06LogArgument / pow2z q11EdgeS003G037082P06LogK) = N3.frac (52304254909623624086929045331446920540474001) (55637651680027100573255378645370000050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (55637651680027100573255378645370000050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1033637019513 : Int) * 55637651680027100573255378645370000050000000 ≤ (52304254909623624086929045331446920540474001 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 45441299716893054596382796012437554467451776 rfl
  have hInt18 : (52304254909623624086929045331446920540474001 : Int) * 1099511627776 < ((1033637019513 : Int)+1) * 55637651680027100573255378645370000050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10196351963134045976872582632932445582548223 rfl
  have hBridge19 : (rdn (q11EdgeS003G037082P06LogArgument / pow2z q11EdgeS003G037082P06LogK)) = N3.frac (1033637019513) 1099511627776 := root129_rdn_cert (1033637019513 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G037082P06LogDown = N3.frac (1033637019513) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1033637019513 : Int) * 1099511627776 = (1033637019513 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G037082P06LogArgument / pow2z q11EdgeS003G037082P06LogK)) = q11EdgeS003G037082P06LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G037082P06LogUp_exact : rup (q11EdgeS003G037082P06LogArgument / pow2z q11EdgeS003G037082P06LogK) = q11EdgeS003G037082P06LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G037082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS003G037082P06LogK]
  have hBridge8 : pow2z q11EdgeS003G037082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G037082P06LogArgument = N3.frac (52304254909623624086929045331446920540474001) (27818825840013550286627689322685000025000000) := rfl
  have hInt10 : (27818825840013550286627689322685000025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (55637651680027100573255378645370000050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (52304254909623624086929045331446920540474001 : Int) * 1 * (55637651680027100573255378645370000050000000 : Int) = (52304254909623624086929045331446920540474001 : Int) * 27818825840013550286627689322685000025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS003G037082P06LogArgument / pow2z q11EdgeS003G037082P06LogK) = N3.frac (52304254909623624086929045331446920540474001) (55637651680027100573255378645370000050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (55637651680027100573255378645370000050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1033637019514 : Int)-1) * 55637651680027100573255378645370000050000000 < (52304254909623624086929045331446920540474001 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 45441299716893054596382796012437554467451775 rfl
  have hInt18 : (52304254909623624086929045331446920540474001 : Int) * 1099511627776 ≤ (1033637019514 : Int) * 55637651680027100573255378645370000050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10196351963134045976872582632932445582548224 rfl
  have hBridge19 : (rup (q11EdgeS003G037082P06LogArgument / pow2z q11EdgeS003G037082P06LogK)) = N3.frac (1033637019514) 1099511627776 := root129_rup_cert (1033637019514 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G037082P06LogUp = N3.frac (516818509757) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1033637019514 : Int) * 549755813888 = (516818509757 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G037082P06LogArgument / pow2z q11EdgeS003G037082P06LogK)) = q11EdgeS003G037082P06LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G037082P06LogY_exact : logCoordinate q11EdgeS003G037082P06LogDown = q11EdgeS003G037082P06LogY := by
  have hBridge1 : q11EdgeS003G037082P06LogDown = N3.frac (1033637019513) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1033637019513 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-65874608263 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS003G037082P06LogDown - (1 : Rat)) = N3.frac (-65874608263) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1033637019513 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2133148647289 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS003G037082P06LogDown + (1 : Rat)) = N3.frac (2133148647289) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2133148647289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2133148647289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-65874608263 : Int) * 1099511627776 * (2133148647289 : Int) = (-65874608263 : Int) * 1099511627776 * (2133148647289 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G037082P06LogDown - (1 : Rat)) / (q11EdgeS003G037082P06LogDown + (1 : Rat))) = N3.frac (-65874608263) (2133148647289) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G037082P06LogDown = ((q11EdgeS003G037082P06LogDown - (1 : Rat)) / (q11EdgeS003G037082P06LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G037082P06LogDown = N3.frac (-65874608263) (2133148647289) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G037082P06LogY = N3.frac (-65874608263) (2133148647289) := rfl
  have hInt23 : (2133148647289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2133148647289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-65874608263 : Int) * 2133148647289 = (-65874608263 : Int) * 2133148647289 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G037082P06LogDown = q11EdgeS003G037082P06LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G037082P06LogH0 : Rat := ((6761647921022952365838144618782905768959000608388646961092002671497827866989463469288975614446356124924393278940559372984265388 : Rat) / 6759497935002812412288874394064455455762174061069160272602720832544922050631222246412348076812928007508528415822309283063497465)
def q11EdgeS003G037082P06LogH1 : Rat := ((495449671503418628659597491097797241564159578870362647488184795425770174787803819939630350904538770467 : Rat) / 1485498438254264813927333729321098108880143411842132220158144292969900546568220631684937886383385646665)
def q11EdgeS003G037082P06LogH2 : Rat := ((65336506481400614139342610772812969926501499880113268659835623340792755793248 : Rat) / 326459987305986457386106925620359242451749909765723168398669249396564413491865)
def q11EdgeS003G037082P06LogH3 : Rat := ((2051360263006711105995560757292110062654086026277775 : Rat) / 14348870462236430100342784587734892700084267326302613)
def q11EdgeS003G037082P06LogH4 : Rat := ((50092609841864029168439252 : Rat) / 450481991991658162177902579)
def q11EdgeS003G037082P06LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G037082P06LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G037082P06LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G037082P06LogP1 : Rat := ((4339464013803707877169 : Rat) / 4550323151430890527049521)
def q11EdgeS003G037082P06LogP2 : Rat := ((18830947927097386989524945990217500391454561 : Rat) / 20705440782447951082745720905822355988577586329441)
def q11EdgeS003G037082P06LogP3 : Rat := ((81716220875450639570945332959595466973097566064422664729432817809 : Rat) / 94216446552954244555875014609050286421861445819833526233382178758027247761)
def q11EdgeS003G037082P06LogP4 : Rat := ((354604599833053375986032589044275134491191287884395688068895968548603667271673327702721 : Rat) / 428715277995458820758249272531341445564254952912592271329911772862886160625749100053373127383372481)
def q11EdgeS003G037082P06LogP5 : Rat := ((1538793900104799443165732871416053064130486994167745315542822327695714935424952743279958713893764974415076849 : Rat) / 1950793054834866497053066203193205037738001172025731680404825637098101601913772654087257742225953248920210221016539475631601)
def q11EdgeS003G037082P06LogP6 : Rat := ((6677540754165434891053971197376343053422548294516443203044129322934413970490459617817165109281434859759612984637082048777787560481 : Rat) / 8876738801065683751097181165684028076169429498512133352674819885975933327996064733966868475460964469740924559635749323796255278220915264116479513121)
theorem q11EdgeS003G037082P06LogH6_exact : hsum (q11EdgeS003G037082P06LogY ^ 2) 6 0 = q11EdgeS003G037082P06LogH6 := by
  have hBridge1 : q11EdgeS003G037082P06LogY = N3.frac (-65874608263) (2133148647289) := rfl
  have hInt2 : (2133148647289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2133148647289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4550323151430890527049521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-65874608263 : Int) * (-65874608263 : Int) * (4550323151430890527049521 : Int) = (4339464013803707877169 : Int) * 2133148647289 * 2133148647289 := rfl
  have hBridge6 : (q11EdgeS003G037082P06LogY * q11EdgeS003G037082P06LogY) = N3.frac (4339464013803707877169) (4550323151430890527049521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G037082P06LogY ^ 2) = (q11EdgeS003G037082P06LogY * q11EdgeS003G037082P06LogY) := pow_two q11EdgeS003G037082P06LogY
  have hBridge8 : (q11EdgeS003G037082P06LogY ^ 2) = N3.frac (4339464013803707877169) (4550323151430890527049521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G037082P06LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G037082P06LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G037082P06LogH5_exact : hsum (q11EdgeS003G037082P06LogY ^ 2) 5 1 = q11EdgeS003G037082P06LogH5 := by
  have hBridge1 : q11EdgeS003G037082P06LogY = N3.frac (-65874608263) (2133148647289) := rfl
  have hInt2 : (2133148647289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2133148647289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4550323151430890527049521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-65874608263 : Int) * (-65874608263 : Int) * (4550323151430890527049521 : Int) = (4339464013803707877169 : Int) * 2133148647289 * 2133148647289 := rfl
  have hBridge6 : (q11EdgeS003G037082P06LogY * q11EdgeS003G037082P06LogY) = N3.frac (4339464013803707877169) (4550323151430890527049521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G037082P06LogY ^ 2) = (q11EdgeS003G037082P06LogY * q11EdgeS003G037082P06LogY) := pow_two q11EdgeS003G037082P06LogY
  have hBridge8 : (q11EdgeS003G037082P06LogY ^ 2) = N3.frac (4339464013803707877169) (4550323151430890527049521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G037082P06LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G037082P06LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4550323151430890527049521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4339464013803707877169 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4550323151430890527049521 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G037082P06LogY ^ 2) * q11EdgeS003G037082P06LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G037082P06LogY ^ 2) * q11EdgeS003G037082P06LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G037082P06LogY ^ 2) * q11EdgeS003G037082P06LogH6)) = q11EdgeS003G037082P06LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G037082P06LogY ^ 2) 5 0 q11EdgeS003G037082P06LogH6 q11EdgeS003G037082P06LogH5 q11EdgeS003G037082P06LogH6_exact hBridge32
theorem q11EdgeS003G037082P06LogH4_exact : hsum (q11EdgeS003G037082P06LogY ^ 2) 4 2 = q11EdgeS003G037082P06LogH4 := by
  have hBridge1 : q11EdgeS003G037082P06LogY = N3.frac (-65874608263) (2133148647289) := rfl
  have hInt2 : (2133148647289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2133148647289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4550323151430890527049521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-65874608263 : Int) * (-65874608263 : Int) * (4550323151430890527049521 : Int) = (4339464013803707877169 : Int) * 2133148647289 * 2133148647289 := rfl
  have hBridge6 : (q11EdgeS003G037082P06LogY * q11EdgeS003G037082P06LogY) = N3.frac (4339464013803707877169) (4550323151430890527049521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G037082P06LogY ^ 2) = (q11EdgeS003G037082P06LogY * q11EdgeS003G037082P06LogY) := pow_two q11EdgeS003G037082P06LogY
  have hBridge8 : (q11EdgeS003G037082P06LogY ^ 2) = N3.frac (4339464013803707877169) (4550323151430890527049521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G037082P06LogH4 = N3.frac (50092609841864029168439252) (450481991991658162177902579) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G037082P06LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4550323151430890527049521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (50053554665739795797544731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4339464013803707877169 : Int) * (1 : Int) * (50053554665739795797544731 : Int) = (4339464013803707877169 : Int) * 4550323151430890527049521 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G037082P06LogY ^ 2) * q11EdgeS003G037082P06LogH5) = N3.frac (4339464013803707877169) (50053554665739795797544731) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (50053554665739795797544731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (450481991991658162177902579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 50053554665739795797544731 + (4339464013803707877169 : Int) * 9) * (450481991991658162177902579 : Int) = (50092609841864029168439252 : Int) * 9 * 50053554665739795797544731 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G037082P06LogY ^ 2) * q11EdgeS003G037082P06LogH5)) = N3.frac (50092609841864029168439252) (450481991991658162177902579) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (450481991991658162177902579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (450481991991658162177902579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (50092609841864029168439252 : Int) * 450481991991658162177902579 = (50092609841864029168439252 : Int) * 450481991991658162177902579 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G037082P06LogY ^ 2) * q11EdgeS003G037082P06LogH5)) = q11EdgeS003G037082P06LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G037082P06LogY ^ 2) 4 1 q11EdgeS003G037082P06LogH5 q11EdgeS003G037082P06LogH4 q11EdgeS003G037082P06LogH5_exact hBridge32
theorem q11EdgeS003G037082P06LogH3_exact : hsum (q11EdgeS003G037082P06LogY ^ 2) 3 3 = q11EdgeS003G037082P06LogH3 := by
  have hBridge1 : q11EdgeS003G037082P06LogY = N3.frac (-65874608263) (2133148647289) := rfl
  have hInt2 : (2133148647289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2133148647289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4550323151430890527049521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-65874608263 : Int) * (-65874608263 : Int) * (4550323151430890527049521 : Int) = (4339464013803707877169 : Int) * 2133148647289 * 2133148647289 := rfl
  have hBridge6 : (q11EdgeS003G037082P06LogY * q11EdgeS003G037082P06LogY) = N3.frac (4339464013803707877169) (4550323151430890527049521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G037082P06LogY ^ 2) = (q11EdgeS003G037082P06LogY * q11EdgeS003G037082P06LogY) := pow_two q11EdgeS003G037082P06LogY
  have hBridge8 : (q11EdgeS003G037082P06LogY ^ 2) = N3.frac (4339464013803707877169) (4550323151430890527049521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G037082P06LogH3 = N3.frac (2051360263006711105995560757292110062654086026277775) (14348870462236430100342784587734892700084267326302613) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G037082P06LogH4 = N3.frac (50092609841864029168439252) (450481991991658162177902579) := rfl
  have hInt19 : (4550323151430890527049521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (450481991991658162177902579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2049838637462347157191826369676413242869181046614659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4339464013803707877169 : Int) * (50092609841864029168439252 : Int) * (2049838637462347157191826369676413242869181046614659 : Int) = (217375077766278400533483945099545683557854237588 : Int) * 4550323151430890527049521 * 450481991991658162177902579 := rfl
  have hBridge23 : ((q11EdgeS003G037082P06LogY ^ 2) * q11EdgeS003G037082P06LogH4) = N3.frac (217375077766278400533483945099545683557854237588) (2049838637462347157191826369676413242869181046614659) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2049838637462347157191826369676413242869181046614659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (14348870462236430100342784587734892700084267326302613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2049838637462347157191826369676413242869181046614659 + (217375077766278400533483945099545683557854237588 : Int) * 7) * (14348870462236430100342784587734892700084267326302613 : Int) = (2051360263006711105995560757292110062654086026277775 : Int) * 7 * 2049838637462347157191826369676413242869181046614659 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G037082P06LogY ^ 2) * q11EdgeS003G037082P06LogH4)) = N3.frac (2051360263006711105995560757292110062654086026277775) (14348870462236430100342784587734892700084267326302613) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (14348870462236430100342784587734892700084267326302613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (14348870462236430100342784587734892700084267326302613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2051360263006711105995560757292110062654086026277775 : Int) * 14348870462236430100342784587734892700084267326302613 = (2051360263006711105995560757292110062654086026277775 : Int) * 14348870462236430100342784587734892700084267326302613 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G037082P06LogY ^ 2) * q11EdgeS003G037082P06LogH4)) = q11EdgeS003G037082P06LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G037082P06LogY ^ 2) 3 2 q11EdgeS003G037082P06LogH4 q11EdgeS003G037082P06LogH3 q11EdgeS003G037082P06LogH4_exact hBridge32
theorem q11EdgeS003G037082P06LogH2_exact : hsum (q11EdgeS003G037082P06LogY ^ 2) 2 4 = q11EdgeS003G037082P06LogH2 := by
  have hBridge1 : q11EdgeS003G037082P06LogY = N3.frac (-65874608263) (2133148647289) := rfl
  have hInt2 : (2133148647289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2133148647289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4550323151430890527049521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-65874608263 : Int) * (-65874608263 : Int) * (4550323151430890527049521 : Int) = (4339464013803707877169 : Int) * 2133148647289 * 2133148647289 := rfl
  have hBridge6 : (q11EdgeS003G037082P06LogY * q11EdgeS003G037082P06LogY) = N3.frac (4339464013803707877169) (4550323151430890527049521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G037082P06LogY ^ 2) = (q11EdgeS003G037082P06LogY * q11EdgeS003G037082P06LogY) := pow_two q11EdgeS003G037082P06LogY
  have hBridge8 : (q11EdgeS003G037082P06LogY ^ 2) = N3.frac (4339464013803707877169) (4550323151430890527049521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G037082P06LogH2 = N3.frac (65336506481400614139342610772812969926501499880113268659835623340792755793248) (326459987305986457386106925620359242451749909765723168398669249396564413491865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G037082P06LogH3 = N3.frac (2051360263006711105995560757292110062654086026277775) (14348870462236430100342784587734892700084267326302613) := rfl
  have hInt19 : (4550323151430890527049521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (14348870462236430100342784587734892700084267326302613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (65291997461197291477221385124071848490349981953144633679733849879312882698373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4339464013803707877169 : Int) * (2051360263006711105995560757292110062654086026277775 : Int) * (65291997461197291477221385124071848490349981953144633679733849879312882698373 : Int) = (8901804040664532424245129748224287230303585393726996020354692295974618975 : Int) * 4550323151430890527049521 * 14348870462236430100342784587734892700084267326302613 := rfl
  have hBridge23 : ((q11EdgeS003G037082P06LogY ^ 2) * q11EdgeS003G037082P06LogH3) = N3.frac (8901804040664532424245129748224287230303585393726996020354692295974618975) (65291997461197291477221385124071848490349981953144633679733849879312882698373) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (65291997461197291477221385124071848490349981953144633679733849879312882698373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (326459987305986457386106925620359242451749909765723168398669249396564413491865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 65291997461197291477221385124071848490349981953144633679733849879312882698373 + (8901804040664532424245129748224287230303585393726996020354692295974618975 : Int) * 5) * (326459987305986457386106925620359242451749909765723168398669249396564413491865 : Int) = (65336506481400614139342610772812969926501499880113268659835623340792755793248 : Int) * 5 * 65291997461197291477221385124071848490349981953144633679733849879312882698373 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G037082P06LogY ^ 2) * q11EdgeS003G037082P06LogH3)) = N3.frac (65336506481400614139342610772812969926501499880113268659835623340792755793248) (326459987305986457386106925620359242451749909765723168398669249396564413491865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (326459987305986457386106925620359242451749909765723168398669249396564413491865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (326459987305986457386106925620359242451749909765723168398669249396564413491865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (65336506481400614139342610772812969926501499880113268659835623340792755793248 : Int) * 326459987305986457386106925620359242451749909765723168398669249396564413491865 = (65336506481400614139342610772812969926501499880113268659835623340792755793248 : Int) * 326459987305986457386106925620359242451749909765723168398669249396564413491865 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G037082P06LogY ^ 2) * q11EdgeS003G037082P06LogH3)) = q11EdgeS003G037082P06LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G037082P06LogY ^ 2) 2 3 q11EdgeS003G037082P06LogH3 q11EdgeS003G037082P06LogH2 q11EdgeS003G037082P06LogH3_exact hBridge32
theorem q11EdgeS003G037082P06LogH1_exact : hsum (q11EdgeS003G037082P06LogY ^ 2) 1 5 = q11EdgeS003G037082P06LogH1 := by
  have hBridge1 : q11EdgeS003G037082P06LogY = N3.frac (-65874608263) (2133148647289) := rfl
  have hInt2 : (2133148647289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2133148647289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4550323151430890527049521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-65874608263 : Int) * (-65874608263 : Int) * (4550323151430890527049521 : Int) = (4339464013803707877169 : Int) * 2133148647289 * 2133148647289 := rfl
  have hBridge6 : (q11EdgeS003G037082P06LogY * q11EdgeS003G037082P06LogY) = N3.frac (4339464013803707877169) (4550323151430890527049521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G037082P06LogY ^ 2) = (q11EdgeS003G037082P06LogY * q11EdgeS003G037082P06LogY) := pow_two q11EdgeS003G037082P06LogY
  have hBridge8 : (q11EdgeS003G037082P06LogY ^ 2) = N3.frac (4339464013803707877169) (4550323151430890527049521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G037082P06LogH1 = N3.frac (495449671503418628659597491097797241564159578870362647488184795425770174787803819939630350904538770467) (1485498438254264813927333729321098108880143411842132220158144292969900546568220631684937886383385646665) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G037082P06LogH2 = N3.frac (65336506481400614139342610772812969926501499880113268659835623340792755793248) (326459987305986457386106925620359242451749909765723168398669249396564413491865) := rfl
  have hInt19 : (4550323151430890527049521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (326459987305986457386106925620359242451749909765723168398669249396564413491865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1485498438254264813927333729321098108880143411842132220158144292969900546568220631684937886383385646665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4339464013803707877169 : Int) * (65336506481400614139342610772812969926501499880113268659835623340792755793248 : Int) * (1485498438254264813927333729321098108880143411842132220158144292969900546568220631684937886383385646665 : Int) = (283525418663690683819581324097871937445108256318574102136697769136659265063609377984388776743554912 : Int) * 4550323151430890527049521 * 326459987305986457386106925620359242451749909765723168398669249396564413491865 := rfl
  have hBridge23 : ((q11EdgeS003G037082P06LogY ^ 2) * q11EdgeS003G037082P06LogH2) = N3.frac (283525418663690683819581324097871937445108256318574102136697769136659265063609377984388776743554912) (1485498438254264813927333729321098108880143411842132220158144292969900546568220631684937886383385646665) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1485498438254264813927333729321098108880143411842132220158144292969900546568220631684937886383385646665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1485498438254264813927333729321098108880143411842132220158144292969900546568220631684937886383385646665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1485498438254264813927333729321098108880143411842132220158144292969900546568220631684937886383385646665 + (283525418663690683819581324097871937445108256318574102136697769136659265063609377984388776743554912 : Int) * 3) * (1485498438254264813927333729321098108880143411842132220158144292969900546568220631684937886383385646665 : Int) = (495449671503418628659597491097797241564159578870362647488184795425770174787803819939630350904538770467 : Int) * 3 * 1485498438254264813927333729321098108880143411842132220158144292969900546568220631684937886383385646665 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G037082P06LogY ^ 2) * q11EdgeS003G037082P06LogH2)) = N3.frac (495449671503418628659597491097797241564159578870362647488184795425770174787803819939630350904538770467) (1485498438254264813927333729321098108880143411842132220158144292969900546568220631684937886383385646665) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1485498438254264813927333729321098108880143411842132220158144292969900546568220631684937886383385646665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1485498438254264813927333729321098108880143411842132220158144292969900546568220631684937886383385646665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (495449671503418628659597491097797241564159578870362647488184795425770174787803819939630350904538770467 : Int) * 1485498438254264813927333729321098108880143411842132220158144292969900546568220631684937886383385646665 = (495449671503418628659597491097797241564159578870362647488184795425770174787803819939630350904538770467 : Int) * 1485498438254264813927333729321098108880143411842132220158144292969900546568220631684937886383385646665 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G037082P06LogY ^ 2) * q11EdgeS003G037082P06LogH2)) = q11EdgeS003G037082P06LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G037082P06LogY ^ 2) 1 4 q11EdgeS003G037082P06LogH2 q11EdgeS003G037082P06LogH1 q11EdgeS003G037082P06LogH2_exact hBridge32
theorem q11EdgeS003G037082P06LogH0_exact : hsum (q11EdgeS003G037082P06LogY ^ 2) 0 6 = q11EdgeS003G037082P06LogH0 := by
  have hBridge1 : q11EdgeS003G037082P06LogY = N3.frac (-65874608263) (2133148647289) := rfl
  have hInt2 : (2133148647289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2133148647289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4550323151430890527049521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-65874608263 : Int) * (-65874608263 : Int) * (4550323151430890527049521 : Int) = (4339464013803707877169 : Int) * 2133148647289 * 2133148647289 := rfl
  have hBridge6 : (q11EdgeS003G037082P06LogY * q11EdgeS003G037082P06LogY) = N3.frac (4339464013803707877169) (4550323151430890527049521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G037082P06LogY ^ 2) = (q11EdgeS003G037082P06LogY * q11EdgeS003G037082P06LogY) := pow_two q11EdgeS003G037082P06LogY
  have hBridge8 : (q11EdgeS003G037082P06LogY ^ 2) = N3.frac (4339464013803707877169) (4550323151430890527049521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G037082P06LogH0 = N3.frac (6761647921022952365838144618782905768959000608388646961092002671497827866989463469288975614446356124924393278940559372984265388) (6759497935002812412288874394064455455762174061069160272602720832544922050631222246412348076812928007508528415822309283063497465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G037082P06LogH1 = N3.frac (495449671503418628659597491097797241564159578870362647488184795425770174787803819939630350904538770467) (1485498438254264813927333729321098108880143411842132220158144292969900546568220631684937886383385646665) := rfl
  have hInt19 : (4550323151430890527049521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1485498438254264813927333729321098108880143411842132220158144292969900546568220631684937886383385646665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (6759497935002812412288874394064455455762174061069160272602720832544922050631222246412348076812928007508528415822309283063497465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4339464013803707877169 : Int) * (495449671503418628659597491097797241564159578870362647488184795425770174787803819939630350904538770467 : Int) * (6759497935002812412288874394064455455762174061069160272602720832544922050631222246412348076812928007508528415822309283063497465 : Int) = (2149986020139953549270224718450313196826547319486688489281838952905816358241222876627537633428117415864863118250089920767923 : Int) * 4550323151430890527049521 * 1485498438254264813927333729321098108880143411842132220158144292969900546568220631684937886383385646665 := rfl
  have hBridge23 : ((q11EdgeS003G037082P06LogY ^ 2) * q11EdgeS003G037082P06LogH1) = N3.frac (2149986020139953549270224718450313196826547319486688489281838952905816358241222876627537633428117415864863118250089920767923) (6759497935002812412288874394064455455762174061069160272602720832544922050631222246412348076812928007508528415822309283063497465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6759497935002812412288874394064455455762174061069160272602720832544922050631222246412348076812928007508528415822309283063497465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (6759497935002812412288874394064455455762174061069160272602720832544922050631222246412348076812928007508528415822309283063497465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 6759497935002812412288874394064455455762174061069160272602720832544922050631222246412348076812928007508528415822309283063497465 + (2149986020139953549270224718450313196826547319486688489281838952905816358241222876627537633428117415864863118250089920767923 : Int) * 1) * (6759497935002812412288874394064455455762174061069160272602720832544922050631222246412348076812928007508528415822309283063497465 : Int) = (6761647921022952365838144618782905768959000608388646961092002671497827866989463469288975614446356124924393278940559372984265388 : Int) * 1 * 6759497935002812412288874394064455455762174061069160272602720832544922050631222246412348076812928007508528415822309283063497465 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G037082P06LogY ^ 2) * q11EdgeS003G037082P06LogH1)) = N3.frac (6761647921022952365838144618782905768959000608388646961092002671497827866989463469288975614446356124924393278940559372984265388) (6759497935002812412288874394064455455762174061069160272602720832544922050631222246412348076812928007508528415822309283063497465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (6759497935002812412288874394064455455762174061069160272602720832544922050631222246412348076812928007508528415822309283063497465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6759497935002812412288874394064455455762174061069160272602720832544922050631222246412348076812928007508528415822309283063497465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (6761647921022952365838144618782905768959000608388646961092002671497827866989463469288975614446356124924393278940559372984265388 : Int) * 6759497935002812412288874394064455455762174061069160272602720832544922050631222246412348076812928007508528415822309283063497465 = (6761647921022952365838144618782905768959000608388646961092002671497827866989463469288975614446356124924393278940559372984265388 : Int) * 6759497935002812412288874394064455455762174061069160272602720832544922050631222246412348076812928007508528415822309283063497465 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G037082P06LogY ^ 2) * q11EdgeS003G037082P06LogH1)) = q11EdgeS003G037082P06LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G037082P06LogY ^ 2) 0 5 q11EdgeS003G037082P06LogH1 q11EdgeS003G037082P06LogH0 q11EdgeS003G037082P06LogH1_exact hBridge32
theorem q11EdgeS003G037082P06LogP0_exact : (q11EdgeS003G037082P06LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G037082P06LogP0 := by
  have hBridge1 : q11EdgeS003G037082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G037082P06LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G037082P06LogP1_exact : (q11EdgeS003G037082P06LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G037082P06LogP1 := by
  have hBridge1 : q11EdgeS003G037082P06LogP1 = N3.frac (4339464013803707877169) (4550323151430890527049521) := rfl
  have hBridge2 : q11EdgeS003G037082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G037082P06LogY = N3.frac (-65874608263) (2133148647289) := rfl
  have hInt4 : (2133148647289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2133148647289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4550323151430890527049521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-65874608263 : Int) * (-65874608263 : Int) * (4550323151430890527049521 : Int) = (4339464013803707877169 : Int) * 2133148647289 * 2133148647289 := rfl
  have hBridge8 : (q11EdgeS003G037082P06LogY * q11EdgeS003G037082P06LogY) = N3.frac (4339464013803707877169) (4550323151430890527049521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G037082P06LogY ^ 2) = (q11EdgeS003G037082P06LogY * q11EdgeS003G037082P06LogY) := pow_two q11EdgeS003G037082P06LogY
  have hBridge10 : (q11EdgeS003G037082P06LogY ^ 2) = N3.frac (4339464013803707877169) (4550323151430890527049521) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4550323151430890527049521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4550323151430890527049521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (4339464013803707877169 : Int) * (4550323151430890527049521 : Int) = (4339464013803707877169 : Int) * 1 * 4550323151430890527049521 := rfl
  have hBridge15 : (q11EdgeS003G037082P06LogP0 * (q11EdgeS003G037082P06LogY ^ 2)) = N3.frac (4339464013803707877169) (4550323151430890527049521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4550323151430890527049521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4550323151430890527049521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4339464013803707877169 : Int) * 4550323151430890527049521 = (4339464013803707877169 : Int) * 4550323151430890527049521 := rfl
  have hBridge19 : (q11EdgeS003G037082P06LogP0 * (q11EdgeS003G037082P06LogY ^ 2)) = q11EdgeS003G037082P06LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G037082P06LogY ^ 2) 0 q11EdgeS003G037082P06LogP0 q11EdgeS003G037082P06LogP1 q11EdgeS003G037082P06LogP0_exact hBridge19
theorem q11EdgeS003G037082P06LogP2_exact : (q11EdgeS003G037082P06LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G037082P06LogP2 := by
  have hBridge1 : q11EdgeS003G037082P06LogP2 = N3.frac (18830947927097386989524945990217500391454561) (20705440782447951082745720905822355988577586329441) := rfl
  have hBridge2 : q11EdgeS003G037082P06LogP1 = N3.frac (4339464013803707877169) (4550323151430890527049521) := rfl
  have hBridge3 : q11EdgeS003G037082P06LogY = N3.frac (-65874608263) (2133148647289) := rfl
  have hInt4 : (2133148647289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2133148647289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4550323151430890527049521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-65874608263 : Int) * (-65874608263 : Int) * (4550323151430890527049521 : Int) = (4339464013803707877169 : Int) * 2133148647289 * 2133148647289 := rfl
  have hBridge8 : (q11EdgeS003G037082P06LogY * q11EdgeS003G037082P06LogY) = N3.frac (4339464013803707877169) (4550323151430890527049521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G037082P06LogY ^ 2) = (q11EdgeS003G037082P06LogY * q11EdgeS003G037082P06LogY) := pow_two q11EdgeS003G037082P06LogY
  have hBridge10 : (q11EdgeS003G037082P06LogY ^ 2) = N3.frac (4339464013803707877169) (4550323151430890527049521) := hBridge9.trans hBridge8
  have hInt11 : (4550323151430890527049521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4550323151430890527049521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (20705440782447951082745720905822355988577586329441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4339464013803707877169 : Int) * (4339464013803707877169 : Int) * (20705440782447951082745720905822355988577586329441 : Int) = (18830947927097386989524945990217500391454561 : Int) * 4550323151430890527049521 * 4550323151430890527049521 := rfl
  have hBridge15 : (q11EdgeS003G037082P06LogP1 * (q11EdgeS003G037082P06LogY ^ 2)) = N3.frac (18830947927097386989524945990217500391454561) (20705440782447951082745720905822355988577586329441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (20705440782447951082745720905822355988577586329441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (20705440782447951082745720905822355988577586329441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (18830947927097386989524945990217500391454561 : Int) * 20705440782447951082745720905822355988577586329441 = (18830947927097386989524945990217500391454561 : Int) * 20705440782447951082745720905822355988577586329441 := rfl
  have hBridge19 : (q11EdgeS003G037082P06LogP1 * (q11EdgeS003G037082P06LogY ^ 2)) = q11EdgeS003G037082P06LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G037082P06LogY ^ 2) 1 q11EdgeS003G037082P06LogP1 q11EdgeS003G037082P06LogP2 q11EdgeS003G037082P06LogP1_exact hBridge19
theorem q11EdgeS003G037082P06LogP3_exact : (q11EdgeS003G037082P06LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G037082P06LogP3 := by
  have hBridge1 : q11EdgeS003G037082P06LogP3 = N3.frac (81716220875450639570945332959595466973097566064422664729432817809) (94216446552954244555875014609050286421861445819833526233382178758027247761) := rfl
  have hBridge2 : q11EdgeS003G037082P06LogP2 = N3.frac (18830947927097386989524945990217500391454561) (20705440782447951082745720905822355988577586329441) := rfl
  have hBridge3 : q11EdgeS003G037082P06LogY = N3.frac (-65874608263) (2133148647289) := rfl
  have hInt4 : (2133148647289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2133148647289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4550323151430890527049521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-65874608263 : Int) * (-65874608263 : Int) * (4550323151430890527049521 : Int) = (4339464013803707877169 : Int) * 2133148647289 * 2133148647289 := rfl
  have hBridge8 : (q11EdgeS003G037082P06LogY * q11EdgeS003G037082P06LogY) = N3.frac (4339464013803707877169) (4550323151430890527049521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G037082P06LogY ^ 2) = (q11EdgeS003G037082P06LogY * q11EdgeS003G037082P06LogY) := pow_two q11EdgeS003G037082P06LogY
  have hBridge10 : (q11EdgeS003G037082P06LogY ^ 2) = N3.frac (4339464013803707877169) (4550323151430890527049521) := hBridge9.trans hBridge8
  have hInt11 : (20705440782447951082745720905822355988577586329441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4550323151430890527049521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (94216446552954244555875014609050286421861445819833526233382178758027247761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (18830947927097386989524945990217500391454561 : Int) * (4339464013803707877169 : Int) * (94216446552954244555875014609050286421861445819833526233382178758027247761 : Int) = (81716220875450639570945332959595466973097566064422664729432817809 : Int) * 20705440782447951082745720905822355988577586329441 * 4550323151430890527049521 := rfl
  have hBridge15 : (q11EdgeS003G037082P06LogP2 * (q11EdgeS003G037082P06LogY ^ 2)) = N3.frac (81716220875450639570945332959595466973097566064422664729432817809) (94216446552954244555875014609050286421861445819833526233382178758027247761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (94216446552954244555875014609050286421861445819833526233382178758027247761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (94216446552954244555875014609050286421861445819833526233382178758027247761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (81716220875450639570945332959595466973097566064422664729432817809 : Int) * 94216446552954244555875014609050286421861445819833526233382178758027247761 = (81716220875450639570945332959595466973097566064422664729432817809 : Int) * 94216446552954244555875014609050286421861445819833526233382178758027247761 := rfl
  have hBridge19 : (q11EdgeS003G037082P06LogP2 * (q11EdgeS003G037082P06LogY ^ 2)) = q11EdgeS003G037082P06LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G037082P06LogY ^ 2) 2 q11EdgeS003G037082P06LogP2 q11EdgeS003G037082P06LogP3 q11EdgeS003G037082P06LogP2_exact hBridge19
theorem q11EdgeS003G037082P06LogP4_exact : (q11EdgeS003G037082P06LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G037082P06LogP4 := by
  have hBridge1 : q11EdgeS003G037082P06LogP4 = N3.frac (354604599833053375986032589044275134491191287884395688068895968548603667271673327702721) (428715277995458820758249272531341445564254952912592271329911772862886160625749100053373127383372481) := rfl
  have hBridge2 : q11EdgeS003G037082P06LogP3 = N3.frac (81716220875450639570945332959595466973097566064422664729432817809) (94216446552954244555875014609050286421861445819833526233382178758027247761) := rfl
  have hBridge3 : q11EdgeS003G037082P06LogY = N3.frac (-65874608263) (2133148647289) := rfl
  have hInt4 : (2133148647289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2133148647289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4550323151430890527049521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-65874608263 : Int) * (-65874608263 : Int) * (4550323151430890527049521 : Int) = (4339464013803707877169 : Int) * 2133148647289 * 2133148647289 := rfl
  have hBridge8 : (q11EdgeS003G037082P06LogY * q11EdgeS003G037082P06LogY) = N3.frac (4339464013803707877169) (4550323151430890527049521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G037082P06LogY ^ 2) = (q11EdgeS003G037082P06LogY * q11EdgeS003G037082P06LogY) := pow_two q11EdgeS003G037082P06LogY
  have hBridge10 : (q11EdgeS003G037082P06LogY ^ 2) = N3.frac (4339464013803707877169) (4550323151430890527049521) := hBridge9.trans hBridge8
  have hInt11 : (94216446552954244555875014609050286421861445819833526233382178758027247761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4550323151430890527049521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (428715277995458820758249272531341445564254952912592271329911772862886160625749100053373127383372481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (81716220875450639570945332959595466973097566064422664729432817809 : Int) * (4339464013803707877169 : Int) * (428715277995458820758249272531341445564254952912592271329911772862886160625749100053373127383372481 : Int) = (354604599833053375986032589044275134491191287884395688068895968548603667271673327702721 : Int) * 94216446552954244555875014609050286421861445819833526233382178758027247761 * 4550323151430890527049521 := rfl
  have hBridge15 : (q11EdgeS003G037082P06LogP3 * (q11EdgeS003G037082P06LogY ^ 2)) = N3.frac (354604599833053375986032589044275134491191287884395688068895968548603667271673327702721) (428715277995458820758249272531341445564254952912592271329911772862886160625749100053373127383372481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (428715277995458820758249272531341445564254952912592271329911772862886160625749100053373127383372481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (428715277995458820758249272531341445564254952912592271329911772862886160625749100053373127383372481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (354604599833053375986032589044275134491191287884395688068895968548603667271673327702721 : Int) * 428715277995458820758249272531341445564254952912592271329911772862886160625749100053373127383372481 = (354604599833053375986032589044275134491191287884395688068895968548603667271673327702721 : Int) * 428715277995458820758249272531341445564254952912592271329911772862886160625749100053373127383372481 := rfl
  have hBridge19 : (q11EdgeS003G037082P06LogP3 * (q11EdgeS003G037082P06LogY ^ 2)) = q11EdgeS003G037082P06LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G037082P06LogY ^ 2) 3 q11EdgeS003G037082P06LogP3 q11EdgeS003G037082P06LogP4 q11EdgeS003G037082P06LogP3_exact hBridge19
theorem q11EdgeS003G037082P06LogP5_exact : (q11EdgeS003G037082P06LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G037082P06LogP5 := by
  have hBridge1 : q11EdgeS003G037082P06LogP5 = N3.frac (1538793900104799443165732871416053064130486994167745315542822327695714935424952743279958713893764974415076849) (1950793054834866497053066203193205037738001172025731680404825637098101601913772654087257742225953248920210221016539475631601) := rfl
  have hBridge2 : q11EdgeS003G037082P06LogP4 = N3.frac (354604599833053375986032589044275134491191287884395688068895968548603667271673327702721) (428715277995458820758249272531341445564254952912592271329911772862886160625749100053373127383372481) := rfl
  have hBridge3 : q11EdgeS003G037082P06LogY = N3.frac (-65874608263) (2133148647289) := rfl
  have hInt4 : (2133148647289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2133148647289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4550323151430890527049521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-65874608263 : Int) * (-65874608263 : Int) * (4550323151430890527049521 : Int) = (4339464013803707877169 : Int) * 2133148647289 * 2133148647289 := rfl
  have hBridge8 : (q11EdgeS003G037082P06LogY * q11EdgeS003G037082P06LogY) = N3.frac (4339464013803707877169) (4550323151430890527049521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G037082P06LogY ^ 2) = (q11EdgeS003G037082P06LogY * q11EdgeS003G037082P06LogY) := pow_two q11EdgeS003G037082P06LogY
  have hBridge10 : (q11EdgeS003G037082P06LogY ^ 2) = N3.frac (4339464013803707877169) (4550323151430890527049521) := hBridge9.trans hBridge8
  have hInt11 : (428715277995458820758249272531341445564254952912592271329911772862886160625749100053373127383372481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4550323151430890527049521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1950793054834866497053066203193205037738001172025731680404825637098101601913772654087257742225953248920210221016539475631601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (354604599833053375986032589044275134491191287884395688068895968548603667271673327702721 : Int) * (4339464013803707877169 : Int) * (1950793054834866497053066203193205037738001172025731680404825637098101601913772654087257742225953248920210221016539475631601 : Int) = (1538793900104799443165732871416053064130486994167745315542822327695714935424952743279958713893764974415076849 : Int) * 428715277995458820758249272531341445564254952912592271329911772862886160625749100053373127383372481 * 4550323151430890527049521 := rfl
  have hBridge15 : (q11EdgeS003G037082P06LogP4 * (q11EdgeS003G037082P06LogY ^ 2)) = N3.frac (1538793900104799443165732871416053064130486994167745315542822327695714935424952743279958713893764974415076849) (1950793054834866497053066203193205037738001172025731680404825637098101601913772654087257742225953248920210221016539475631601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1950793054834866497053066203193205037738001172025731680404825637098101601913772654087257742225953248920210221016539475631601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1950793054834866497053066203193205037738001172025731680404825637098101601913772654087257742225953248920210221016539475631601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1538793900104799443165732871416053064130486994167745315542822327695714935424952743279958713893764974415076849 : Int) * 1950793054834866497053066203193205037738001172025731680404825637098101601913772654087257742225953248920210221016539475631601 = (1538793900104799443165732871416053064130486994167745315542822327695714935424952743279958713893764974415076849 : Int) * 1950793054834866497053066203193205037738001172025731680404825637098101601913772654087257742225953248920210221016539475631601 := rfl
  have hBridge19 : (q11EdgeS003G037082P06LogP4 * (q11EdgeS003G037082P06LogY ^ 2)) = q11EdgeS003G037082P06LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G037082P06LogY ^ 2) 4 q11EdgeS003G037082P06LogP4 q11EdgeS003G037082P06LogP5 q11EdgeS003G037082P06LogP4_exact hBridge19
theorem q11EdgeS003G037082P06LogP6_exact : (q11EdgeS003G037082P06LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G037082P06LogP6 := by
  have hBridge1 : q11EdgeS003G037082P06LogP6 = N3.frac (6677540754165434891053971197376343053422548294516443203044129322934413970490459617817165109281434859759612984637082048777787560481) (8876738801065683751097181165684028076169429498512133352674819885975933327996064733966868475460964469740924559635749323796255278220915264116479513121) := rfl
  have hBridge2 : q11EdgeS003G037082P06LogP5 = N3.frac (1538793900104799443165732871416053064130486994167745315542822327695714935424952743279958713893764974415076849) (1950793054834866497053066203193205037738001172025731680404825637098101601913772654087257742225953248920210221016539475631601) := rfl
  have hBridge3 : q11EdgeS003G037082P06LogY = N3.frac (-65874608263) (2133148647289) := rfl
  have hInt4 : (2133148647289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2133148647289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4550323151430890527049521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-65874608263 : Int) * (-65874608263 : Int) * (4550323151430890527049521 : Int) = (4339464013803707877169 : Int) * 2133148647289 * 2133148647289 := rfl
  have hBridge8 : (q11EdgeS003G037082P06LogY * q11EdgeS003G037082P06LogY) = N3.frac (4339464013803707877169) (4550323151430890527049521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G037082P06LogY ^ 2) = (q11EdgeS003G037082P06LogY * q11EdgeS003G037082P06LogY) := pow_two q11EdgeS003G037082P06LogY
  have hBridge10 : (q11EdgeS003G037082P06LogY ^ 2) = N3.frac (4339464013803707877169) (4550323151430890527049521) := hBridge9.trans hBridge8
  have hInt11 : (1950793054834866497053066203193205037738001172025731680404825637098101601913772654087257742225953248920210221016539475631601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4550323151430890527049521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8876738801065683751097181165684028076169429498512133352674819885975933327996064733966868475460964469740924559635749323796255278220915264116479513121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1538793900104799443165732871416053064130486994167745315542822327695714935424952743279958713893764974415076849 : Int) * (4339464013803707877169 : Int) * (8876738801065683751097181165684028076169429498512133352674819885975933327996064733966868475460964469740924559635749323796255278220915264116479513121 : Int) = (6677540754165434891053971197376343053422548294516443203044129322934413970490459617817165109281434859759612984637082048777787560481 : Int) * 1950793054834866497053066203193205037738001172025731680404825637098101601913772654087257742225953248920210221016539475631601 * 4550323151430890527049521 := rfl
  have hBridge15 : (q11EdgeS003G037082P06LogP5 * (q11EdgeS003G037082P06LogY ^ 2)) = N3.frac (6677540754165434891053971197376343053422548294516443203044129322934413970490459617817165109281434859759612984637082048777787560481) (8876738801065683751097181165684028076169429498512133352674819885975933327996064733966868475460964469740924559635749323796255278220915264116479513121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (8876738801065683751097181165684028076169429498512133352674819885975933327996064733966868475460964469740924559635749323796255278220915264116479513121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (8876738801065683751097181165684028076169429498512133352674819885975933327996064733966868475460964469740924559635749323796255278220915264116479513121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6677540754165434891053971197376343053422548294516443203044129322934413970490459617817165109281434859759612984637082048777787560481 : Int) * 8876738801065683751097181165684028076169429498512133352674819885975933327996064733966868475460964469740924559635749323796255278220915264116479513121 = (6677540754165434891053971197376343053422548294516443203044129322934413970490459617817165109281434859759612984637082048777787560481 : Int) * 8876738801065683751097181165684028076169429498512133352674819885975933327996064733966868475460964469740924559635749323796255278220915264116479513121 := rfl
  have hBridge19 : (q11EdgeS003G037082P06LogP5 * (q11EdgeS003G037082P06LogY ^ 2)) = q11EdgeS003G037082P06LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G037082P06LogY ^ 2) 5 q11EdgeS003G037082P06LogP5 q11EdgeS003G037082P06LogP6 q11EdgeS003G037082P06LogP5_exact hBridge19
def q11EdgeS003G037082P06LogPositive : QI := ⟨((347096438471 : Rat) / 549755813888), ((43387054809 : Rat) / 68719476736)⟩
theorem q11EdgeS003G037082P06LogPositive_exact : logPos q11EdgeS003G037082P06LogArgument q11EdgeS003G037082P06LogK = q11EdgeS003G037082P06LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G037082P06LogArgument q11EdgeS003G037082P06LogK q11EdgeS003G037082P06LogDown q11EdgeS003G037082P06LogUp q11EdgeS003G037082P06LogY q11EdgeS003G037082P06LogH0 q11EdgeS003G037082P06LogP6 q11EdgeS003G037082P06LogPositive
    q11EdgeS003G037082P06LogDown_exact q11EdgeS003G037082P06LogUp_exact q11EdgeS003G037082P06LogY_exact q11EdgeS003G037082P06LogH0_exact q11EdgeS003G037082P06LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G037082P06LogDown = N3.frac (1033637019513) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G037082P06LogUp = N3.frac (516818509757) (549755813888) := rfl
  have hBridge6 : q11EdgeS003G037082P06LogY = N3.frac (-65874608263) (2133148647289) := rfl
  have hBridge7 : q11EdgeS003G037082P06LogH0 = N3.frac (6761647921022952365838144618782905768959000608388646961092002671497827866989463469288975614446356124924393278940559372984265388) (6759497935002812412288874394064455455762174061069160272602720832544922050631222246412348076812928007508528415822309283063497465) := rfl
  have hBridge8 : q11EdgeS003G037082P06LogP6 = N3.frac (6677540754165434891053971197376343053422548294516443203044129322934413970490459617817165109281434859759612984637082048777787560481) (8876738801065683751097181165684028076169429498512133352674819885975933327996064733966868475460964469740924559635749323796255278220915264116479513121) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1033637019513 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1033637019512 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G037082P06LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2133148647289 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2133148647288 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-65874608263 : Int) * 1 < (0 : Int) * 2133148647289 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 65874608262 rfl
  have hBridge16 : q11EdgeS003G037082P06LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G037082P06LogY) = N3.frac (65874608263) (2133148647289) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-65874608263) (2133148647289))
  have hInt18 : (2133148647289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6759497935002812412288874394064455455762174061069160272602720832544922050631222246412348076812928007508528415822309283063497465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (14419013876404038141684631374003022686135477578863442912577632431244100359629939703523224133359718045524159425342377151755087015358030622385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-65874608263 : Int) * (6761647921022952365838144618782905768959000608388646961092002671497827866989463469288975614446356124924393278940559372984265388 : Int) * (14419013876404038141684631374003022686135477578863442912577632431244100359629939703523224133359718045524159425342377151755087015358030622385 : Int) = (-445420908009715349331296840425065389371016950385580790218541078687068886193335775187960199746213433357185097743159436357431387697329701044 : Int) * 2133148647289 * 6759497935002812412288874394064455455762174061069160272602720832544922050631222246412348076812928007508528415822309283063497465 := rfl
  have hBridge22 : (q11EdgeS003G037082P06LogY * q11EdgeS003G037082P06LogH0) = N3.frac (-445420908009715349331296840425065389371016950385580790218541078687068886193335775187960199746213433357185097743159436357431387697329701044) (14419013876404038141684631374003022686135477578863442912577632431244100359629939703523224133359718045524159425342377151755087015358030622385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (14419013876404038141684631374003022686135477578863442912577632431244100359629939703523224133359718045524159425342377151755087015358030622385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (14419013876404038141684631374003022686135477578863442912577632431244100359629939703523224133359718045524159425342377151755087015358030622385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-445420908009715349331296840425065389371016950385580790218541078687068886193335775187960199746213433357185097743159436357431387697329701044 : Int) * (14419013876404038141684631374003022686135477578863442912577632431244100359629939703523224133359718045524159425342377151755087015358030622385 : Int) = (-890841816019430698662593680850130778742033900771161580437082157374137772386671550375920399492426866714370195486318872714862775394659402088 : Int) * 1 * 14419013876404038141684631374003022686135477578863442912577632431244100359629939703523224133359718045524159425342377151755087015358030622385 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G037082P06LogY * q11EdgeS003G037082P06LogH0)) = N3.frac (-890841816019430698662593680850130778742033900771161580437082157374137772386671550375920399492426866714370195486318872714862775394659402088) (14419013876404038141684631374003022686135477578863442912577632431244100359629939703523224133359718045524159425342377151755087015358030622385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2133148647289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (8876738801065683751097181165684028076169429498512133352674819885975933327996064733966868475460964469740924559635749323796255278220915264116479513121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (18935403365831042965290819373159852677073515591526010899411872409661279400224057440376703139372934049351144396671196680621878404980671738157560435146942476578969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (65874608263 : Int) * (6677540754165434891053971197376343053422548294516443203044129322934413970490459617817165109281434859759612984637082048777787560481 : Int) * (18935403365831042965290819373159852677073515591526010899411872409661279400224057440376703139372934049351144396671196680621878404980671738157560435146942476578969 : Int) = (439880381340865608943212435817651652027711650312469447012620988250215941947533469302526446731106106805216847711456017186626213482520294854503 : Int) * 2133148647289 * 8876738801065683751097181165684028076169429498512133352674819885975933327996064733966868475460964469740924559635749323796255278220915264116479513121 := rfl
  have hBridge32 : ((-q11EdgeS003G037082P06LogY) * q11EdgeS003G037082P06LogP6) = N3.frac (439880381340865608943212435817651652027711650312469447012620988250215941947533469302526446731106106805216847711456017186626213482520294854503) (18935403365831042965290819373159852677073515591526010899411872409661279400224057440376703139372934049351144396671196680621878404980671738157560435146942476578969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2133148647289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2133148647289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4550323151430890527049521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-65874608263 : Int) * (-65874608263 : Int) * (4550323151430890527049521 : Int) = (4339464013803707877169 : Int) * 2133148647289 * 2133148647289 := rfl
  have hBridge37 : (q11EdgeS003G037082P06LogY * q11EdgeS003G037082P06LogY) = N3.frac (4339464013803707877169) (4550323151430890527049521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G037082P06LogY ^ 2) = (q11EdgeS003G037082P06LogY * q11EdgeS003G037082P06LogY) := pow_two q11EdgeS003G037082P06LogY
  have hBridge39 : (q11EdgeS003G037082P06LogY ^ 2) = N3.frac (4339464013803707877169) (4550323151430890527049521) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4550323151430890527049521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4550323151430890527049521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4550323151430890527049521 - (4339464013803707877169 : Int) * 1) * (4550323151430890527049521 : Int) = (4545983687417086819172352 : Int) * 1 * 4550323151430890527049521 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G037082P06LogY ^ 2)) = N3.frac (4545983687417086819172352) (4550323151430890527049521) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (18935403365831042965290819373159852677073515591526010899411872409661279400224057440376703139372934049351144396671196680621878404980671738157560435146942476578969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4550323151430890527049521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (18917345417250612480904904540179520924279639757744507415194366818177547262348039649441496129634988384433195792257178611436435494511845475027949474505378683158528 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4545983687417086819172352 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (439880381340865608943212435817651652027711650312469447012620988250215941947533469302526446731106106805216847711456017186626213482520294854503 : Int) * 4550323151430890527049521 * (18917345417250612480904904540179520924279639757744507415194366818177547262348039649441496129634988384433195792257178611436435494511845475027949474505378683158528 : Int) = (439880381340865608943212435817651652027711650312469447012620988250215941947533469302526446731106106805216847711456017186626213482520294854503 : Int) * 18935403365831042965290819373159852677073515591526010899411872409661279400224057440376703139372934049351144396671196680621878404980671738157560435146942476578969 * (4545983687417086819172352 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G037082P06LogY) * q11EdgeS003G037082P06LogP6) / ((1 : Rat) - (q11EdgeS003G037082P06LogY ^ 2))) = N3.frac (439880381340865608943212435817651652027711650312469447012620988250215941947533469302526446731106106805216847711456017186626213482520294854503) (18917345417250612480904904540179520924279639757744507415194366818177547262348039649441496129634988384433195792257178611436435494511845475027949474505378683158528) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (18917345417250612480904904540179520924279639757744507415194366818177547262348039649441496129634988384433195792257178611436435494511845475027949474505378683158528 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (9458672708625306240452452270089760462139819878872253707597183409088773631174019824720748064817494192216597896128589305718217747255922737513974737252689341579264 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (439880381340865608943212435817651652027711650312469447012620988250215941947533469302526446731106106805216847711456017186626213482520294854503 : Int) * (9458672708625306240452452270089760462139819878872253707597183409088773631174019824720748064817494192216597896128589305718217747255922737513974737252689341579264 : Int) = (439880381340865608943212435817651652027711650312469447012620988250215941947533469302526446731106106805216847711456017186626213482520294854503 : Int) * 1 * 18917345417250612480904904540179520924279639757744507415194366818177547262348039649441496129634988384433195792257178611436435494511845475027949474505378683158528 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G037082P06LogY) * q11EdgeS003G037082P06LogP6) / ((1 : Rat) - (q11EdgeS003G037082P06LogY ^ 2)))) = N3.frac (439880381340865608943212435817651652027711650312469447012620988250215941947533469302526446731106106805216847711456017186626213482520294854503) (9458672708625306240452452270089760462139819878872253707597183409088773631174019824720748064817494192216597896128589305718217747255922737513974737252689341579264) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS003G037082P06LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS003G037082P06LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS003G037082P06LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G037082P06LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((516818509757 : Int) * 1099511627776 - (1033637019513 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS003G037082P06LogUp - q11EdgeS003G037082P06LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1033637019513 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1033637019513 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (1033637019513 : Int) = (1 : Int) * 1099511627776 * (1033637019513 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G037082P06LogUp - q11EdgeS003G037082P06LogDown) / q11EdgeS003G037082P06LogDown) = N3.frac (1) (1033637019513) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (14419013876404038141684631374003022686135477578863442912577632431244100359629939703523224133359718045524159425342377151755087015358030622385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (9458672708625306240452452270089760462139819878872253707597183409088773631174019824720748064817494192216597896128589305718217747255922737513974737252689341579264 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (1560680996923175529674654624564810476253070280013921861753535262499647649143713271078923430694886541715738652861217235443505928297227251689805831646693741360578560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-890841816019430698662593680850130778742033900771161580437082157374137772386671550375920399492426866714370195486318872714862775394659402088 : Int) * 9458672708625306240452452270089760462139819878872253707597183409088773631174019824720748064817494192216597896128589305718217747255922737513974737252689341579264 - (439880381340865608943212435817651652027711650312469447012620988250215941947533469302526446731106106805216847711456017186626213482520294854503 : Int) * 14419013876404038141684631374003022686135477578863442912577632431244100359629939703523224133359718045524159425342377151755087015358030622385) * (1560680996923175529674654624564810476253070280013921861753535262499647649143713271078923430694886541715738652861217235443505928297227251689805831646693741360578560 : Int) = (-96422675326032038419638109378973503675369816253437921297635905032196114384050473170242371421190025406248920050660103546616675300019592078037223489524091873389923 : Int) * 14419013876404038141684631374003022686135477578863442912577632431244100359629939703523224133359718045524159425342377151755087015358030622385 * 9458672708625306240452452270089760462139819878872253707597183409088773631174019824720748064817494192216597896128589305718217747255922737513974737252689341579264 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G037082P06LogY * q11EdgeS003G037082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS003G037082P06LogY) * q11EdgeS003G037082P06LogP6) / ((1 : Rat) - (q11EdgeS003G037082P06LogY ^ 2))))) = N3.frac (-96422675326032038419638109378973503675369816253437921297635905032196114384050473170242371421190025406248920050660103546616675300019592078037223489524091873389923) (1560680996923175529674654624564810476253070280013921861753535262499647649143713271078923430694886541715738652861217235443505928297227251689805831646693741360578560) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G037082P06LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (1560680996923175529674654624564810476253070280013921861753535262499647649143713271078923430694886541715738652861217235443505928297227251689805831646693741360578560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (148838138286893418281045401054841086983973529817001520324090505838360562242862059696094840116013197108816018377420161766386597470972752732258399166745542656000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-96422675326032038419638109378973503675369816253437921297635905032196114384050473170242371421190025406248920050660103546616675300019592078037223489524091873389923 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 1560680996923175529674654624564810476253070280013921861753535262499647649143713271078923430694886541715738652861217235443505928297227251689805831646693741360578560) * (148838138286893418281045401054841086983973529817001520324090505838360562242862059696094840116013197108816018377420161766386597470972752732258399166745542656000000000000000000000 : Int) = (93971153015589881929658375554462523867459829881239981332380220904086914574387485042566503970671939776579579231054297695496229693618101643902459416823319795646992365231259569677 : Int) * 1560680996923175529674654624564810476253070280013921861753535262499647649143713271078923430694886541715738652861217235443505928297227251689805831646693741360578560 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G037082P06LogY * q11EdgeS003G037082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS003G037082P06LogY) * q11EdgeS003G037082P06LogP6) / ((1 : Rat) - (q11EdgeS003G037082P06LogY ^ 2))))) + ((q11EdgeS003G037082P06LogK : Rat) * L2.lo)) = N3.frac (93971153015589881929658375554462523867459829881239981332380220904086914574387485042566503970671939776579579231054297695496229693618101643902459416823319795646992365231259569677) (148838138286893418281045401054841086983973529817001520324090505838360562242862059696094840116013197108816018377420161766386597470972752732258399166745542656000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (14419013876404038141684631374003022686135477578863442912577632431244100359629939703523224133359718045524159425342377151755087015358030622385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (9458672708625306240452452270089760462139819878872253707597183409088773631174019824720748064817494192216597896128589305718217747255922737513974737252689341579264 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (1560680996923175529674654624564810476253070280013921861753535262499647649143713271078923430694886541715738652861217235443505928297227251689805831646693741360578560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-890841816019430698662593680850130778742033900771161580437082157374137772386671550375920399492426866714370195486318872714862775394659402088 : Int) * 9458672708625306240452452270089760462139819878872253707597183409088773631174019824720748064817494192216597896128589305718217747255922737513974737252689341579264 + (439880381340865608943212435817651652027711650312469447012620988250215941947533469302526446731106106805216847711456017186626213482520294854503 : Int) * 14419013876404038141684631374003022686135477578863442912577632431244100359629939703523224133359718045524159425342377151755087015358030622385) * (1560680996923175529674654624564810476253070280013921861753535262499647649143713271078923430694886541715738652861217235443505928297227251689805831646693741360578560 : Int) = (-96422675326032038274477583536487852724109712433612876128491060429081196869885547047671110578503980536415192629395088300895115555239106406450573040292394571403933 : Int) * 14419013876404038141684631374003022686135477578863442912577632431244100359629939703523224133359718045524159425342377151755087015358030622385 * 9458672708625306240452452270089760462139819878872253707597183409088773631174019824720748064817494192216597896128589305718217747255922737513974737252689341579264 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G037082P06LogY * q11EdgeS003G037082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS003G037082P06LogY) * q11EdgeS003G037082P06LogP6) / ((1 : Rat) - (q11EdgeS003G037082P06LogY ^ 2))))) = N3.frac (-96422675326032038274477583536487852724109712433612876128491060429081196869885547047671110578503980536415192629395088300895115555239106406450573040292394571403933) (1560680996923175529674654624564810476253070280013921861753535262499647649143713271078923430694886541715738652861217235443505928297227251689805831646693741360578560) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (1560680996923175529674654624564810476253070280013921861753535262499647649143713271078923430694886541715738652861217235443505928297227251689805831646693741360578560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1033637019513 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (1560680996923175529674654624564810476253070280013921861753535262499647649143713271078923430694886541715738652861217235443505928297227251689805831646693741360578560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-96422675326032038274477583536487852724109712433612876128491060429081196869885547047671110578503980536415192629395088300895115555239106406450573040292394571403933 : Int) * 1033637019513 + (1 : Int) * 1560680996923175529674654624564810476253070280013921861753535262499647649143713271078923430694886541715738652861217235443505928297227251689805831646693741360578560) * (1560680996923175529674654624564810476253070280013921861753535262499647649143713271078923430694886541715738652861217235443505928297227251689805831646693741360578560 : Int) = (-96422675324522145567985227759857066137359942631443630899957794188240446098605031886984118007036785202216142106349119748429179379216292473160589253525519739654813 : Int) * 1560680996923175529674654624564810476253070280013921861753535262499647649143713271078923430694886541715738652861217235443505928297227251689805831646693741360578560 * 1033637019513 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G037082P06LogY * q11EdgeS003G037082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS003G037082P06LogY) * q11EdgeS003G037082P06LogP6) / ((1 : Rat) - (q11EdgeS003G037082P06LogY ^ 2))))) + ((q11EdgeS003G037082P06LogUp - q11EdgeS003G037082P06LogDown) / q11EdgeS003G037082P06LogDown)) = N3.frac (-96422675324522145567985227759857066137359942631443630899957794188240446098605031886984118007036785202216142106349119748429179379216292473160589253525519739654813) (1560680996923175529674654624564810476253070280013921861753535262499647649143713271078923430694886541715738652861217235443505928297227251689805831646693741360578560) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G037082P06LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (1560680996923175529674654624564810476253070280013921861753535262499647649143713271078923430694886541715738652861217235443505928297227251689805831646693741360578560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (148838138286893418281045401054841086983973529817001520324090505838360562242862059696094840116013197108816018377420161766386597470972752732258399166745542656000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-96422675324522145567985227759857066137359942631443630899957794188240446098605031886984118007036785202216142106349119748429179379216292473160589253525519739654813 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 1560680996923175529674654624564810476253070280013921861753535262499647649143713271078923430694886541715738652861217235443505928297227251689805831646693741360578560) * (148838138286893418281045401054841086983973529817001520324090505838360562242862059696094840116013197108816018377420161766386597470972752732258399166745542656000000000000000000000 : Int) = (93971153015733876533121888224601799710859309580046658280348816516037749816391781969614033292656893988302115449221208853095033649999376519573859502682217899878341912774469956083 : Int) * 1560680996923175529674654624564810476253070280013921861753535262499647649143713271078923430694886541715738652861217235443505928297227251689805831646693741360578560 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G037082P06LogY * q11EdgeS003G037082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS003G037082P06LogY) * q11EdgeS003G037082P06LogP6) / ((1 : Rat) - (q11EdgeS003G037082P06LogY ^ 2))))) + ((q11EdgeS003G037082P06LogUp - q11EdgeS003G037082P06LogDown) / q11EdgeS003G037082P06LogDown)) + ((q11EdgeS003G037082P06LogK : Rat) * L2.hi)) = N3.frac (93971153015733876533121888224601799710859309580046658280348816516037749816391781969614033292656893988302115449221208853095033649999376519573859502682217899878341912774469956083) (148838138286893418281045401054841086983973529817001520324090505838360562242862059696094840116013197108816018377420161766386597470972752732258399166745542656000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (148838138286893418281045401054841086983973529817001520324090505838360562242862059696094840116013197108816018377420161766386597470972752732258399166745542656000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (694192876942 : Int) * 148838138286893418281045401054841086983973529817001520324090505838360562242862059696094840116013197108816018377420161766386597470972752732258399166745542656000000000000000000000 ≤ (93971153015589881929658375554462523867459829881239981332380220904086914574387485042566503970671939776579579231054297695496229693618101643902459416823319795646992365231259569677 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 89020777070845171900680468268953920575112462288957505279499486581168592823326166910357524026146493142828399292600484335748142886565491854684195884408416622066516134335560548352 rfl
  have hInt115 : (93971153015589881929658375554462523867459829881239981332380220904086914574387485042566503970671939776579579231054297695496229693618101643902459416823319795646992365231259569677 : Int) * 1099511627776 < ((694192876942 : Int)+1) * 148838138286893418281045401054841086983973529817001520324090505838360562242862059696094840116013197108816018377420161766386597470972752732258399166745542656000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 59817361216048246380364932785887166408861067528044015044591019257191969419535892785737316089866703965987619084819677430638454584407260877574203282337126033933483865664439451647 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G037082P06LogY * q11EdgeS003G037082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS003G037082P06LogY) * q11EdgeS003G037082P06LogP6) / ((1 : Rat) - (q11EdgeS003G037082P06LogY ^ 2))))) + ((q11EdgeS003G037082P06LogK : Rat) * L2.lo))) = N3.frac (694192876942) 1099511627776 := root129_rdn_cert (694192876942 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (148838138286893418281045401054841086983973529817001520324090505838360562242862059696094840116013197108816018377420161766386597470972752732258399166745542656000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((694192876944 : Int)-1) * 148838138286893418281045401054841086983973529817001520324090505838360562242862059696094840116013197108816018377420161766386597470972752732258399166745542656000000000000000000000 < (93971153015733876533121888224601799710859309580046658280348816516037749816391781969614033292656893988302115449221208853095033649999376519573859502682217899878341912774469956083 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 98506379629078216987270398420150022657534508270282202780162676561739433624927793749029312622006034133827930668617732200845986451145868414089010354794528274542869788426562961407 rfl
  have hInt119 : (93971153015733876533121888224601799710859309580046658280348816516037749816391781969614033292656893988302115449221208853095033649999376519573859502682217899878341912774469956083 : Int) * 1099511627776 ≤ (694192876944 : Int) * 148838138286893418281045401054841086983973529817001520324090505838360562242862059696094840116013197108816018377420161766386597470972752732258399166745542656000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 50331758657815201293775002634691064326439021546719317543927829276621128617934265947065527494007162974988087708802429565540611019826884318169388811951014381457130211573437038592 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G037082P06LogY * q11EdgeS003G037082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS003G037082P06LogY) * q11EdgeS003G037082P06LogP6) / ((1 : Rat) - (q11EdgeS003G037082P06LogY ^ 2))))) + ((q11EdgeS003G037082P06LogUp - q11EdgeS003G037082P06LogDown) / q11EdgeS003G037082P06LogDown)) + ((q11EdgeS003G037082P06LogK : Rat) * L2.hi))) = N3.frac (694192876944) 1099511627776 := root129_rup_cert (694192876944 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G037082P06LogPositive.lo = N3.frac (347096438471) (549755813888) := rfl
  have hBridge122 : q11EdgeS003G037082P06LogPositive.hi = N3.frac (43387054809) (68719476736) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (694192876942 : Int) * 549755813888 = (347096438471 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G037082P06LogY * q11EdgeS003G037082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS003G037082P06LogY) * q11EdgeS003G037082P06LogP6) / ((1 : Rat) - (q11EdgeS003G037082P06LogY ^ 2))))) + ((q11EdgeS003G037082P06LogK : Rat) * L2.lo))) = q11EdgeS003G037082P06LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (694192876944 : Int) * 68719476736 = (43387054809 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G037082P06LogY * q11EdgeS003G037082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS003G037082P06LogY) * q11EdgeS003G037082P06LogP6) / ((1 : Rat) - (q11EdgeS003G037082P06LogY ^ 2))))) + ((q11EdgeS003G037082P06LogUp - q11EdgeS003G037082P06LogDown) / q11EdgeS003G037082P06LogDown)) + ((q11EdgeS003G037082P06LogK : Rat) * L2.hi))) = q11EdgeS003G037082P06LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G037082P06LogValue : QI := ⟨((347096438471 : Rat) / 549755813888), ((43387054809 : Rat) / 68719476736)⟩
theorem q11EdgeS003G037082P06LogValue_exact : logI q11EdgeS003G037082P06LogArgument = q11EdgeS003G037082P06LogValue := by
  refine q11LogI082_exact q11EdgeS003G037082P06LogArgument q11EdgeS003G037082P06LogK q11EdgeS003G037082P06LogPositive q11EdgeS003G037082P06LogValue q11EdgeS003G037082P06LogK_exact q11EdgeS003G037082P06LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G037082P06LogArgument = N3.frac (52304254909623624086929045331446920540474001) (27818825840013550286627689322685000025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (27818825840013550286627689322685000025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27818825840013550286627689322685000024999999 rfl
  have hInt7 : (0 : Int) * 27818825840013550286627689322685000025000000 < (52304254909623624086929045331446920540474001 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 52304254909623624086929045331446920540474000 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G037082P06LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G037082P06LogPositive.lo = N3.frac (347096438471) (549755813888) := rfl
  have hBridge10 : q11EdgeS003G037082P06LogPositive.hi = N3.frac (43387054809) (68719476736) := rfl
  have hBridge11 : q11EdgeS003G037082P06LogValue.lo = N3.frac (347096438471) (549755813888) := rfl
  have hBridge12 : q11EdgeS003G037082P06LogValue.hi = N3.frac (43387054809) (68719476736) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (347096438471 : Int) * 549755813888 = (347096438471 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS003G037082P06LogPositive.lo = q11EdgeS003G037082P06LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (43387054809 : Int) * 68719476736 = (43387054809 : Int) * 68719476736 := rfl
  have hBridge20 : q11EdgeS003G037082P06LogPositive.hi = q11EdgeS003G037082P06LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G037082P06AtanMagnitude : Rat := ((6716436314843685737001 : Rat) / 2682114490150000000000)
def q11EdgeS003G037082P06AtanReduced : Rat := ((2682114490150000000000 : Rat) / 6716436314843685737001)
def q11EdgeS003G037082P06AtanRatio : Rat := ((-1352207334543685737001 : Rat) / 16114987119837371474002)
def q11EdgeS003G037082P06AtanDown : Rat := ((-46129968223 : Rat) / 549755813888)
def q11EdgeS003G037082P06AtanUp : Rat := ((-92259936445 : Rat) / 1099511627776)
def q11EdgeS003G037082P06AtanIndex : Nat := 2
theorem q11EdgeS003G037082P06AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G037082P06AtanArgument = q11EdgeS003G037082P06AtanMagnitude := by
  have hBridge1 : q11EdgeS003G037082P06AtanArgument = N3.frac (6716436314843685737001) (2682114490150000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (2682114490150000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2682114490149999999999 rfl
  have hInt5 : (0 : Int) * 2682114490150000000000 ≤ (6716436314843685737001 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6716436314843685737001 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G037082P06AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G037082P06AtanMagnitude = N3.frac (6716436314843685737001) (2682114490150000000000) := rfl
  have hInt8 : (2682114490150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2682114490150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (6716436314843685737001 : Int) * 2682114490150000000000 = (6716436314843685737001 : Int) * 2682114490150000000000 := rfl
  have hBridge11 : q11EdgeS003G037082P06AtanArgument = q11EdgeS003G037082P06AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G037082P06AtanReduced_exact : q11AtanPArg082 q11EdgeS003G037082P06AtanMagnitude = q11EdgeS003G037082P06AtanReduced := by
  have hBridge1 : q11EdgeS003G037082P06AtanMagnitude = N3.frac (6716436314843685737001) (2682114490150000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (2682114490150000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2682114490149999999999 rfl
  have hInt5 : (1 : Int) * 2682114490150000000000 < (6716436314843685737001 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4034321824693685737000 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G037082P06AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2682114490150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (6716436314843685737001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (6716436314843685737001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 2682114490150000000000 * (6716436314843685737001 : Int) = (2682114490150000000000 : Int) * 1 * (6716436314843685737001 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G037082P06AtanMagnitude) = N3.frac (2682114490150000000000) (6716436314843685737001) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G037082P06AtanReduced = N3.frac (2682114490150000000000) (6716436314843685737001) := rfl
  have hInt14 : (6716436314843685737001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (6716436314843685737001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2682114490150000000000 : Int) * 6716436314843685737001 = (2682114490150000000000 : Int) * 6716436314843685737001 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G037082P06AtanMagnitude) = q11EdgeS003G037082P06AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G037082P06AtanIndex_exact : atIdx q11EdgeS003G037082P06AtanReduced = q11EdgeS003G037082P06AtanIndex := by
  have hBridge1 : q11EdgeS003G037082P06AtanReduced = N3.frac (2682114490150000000000) (6716436314843685737001) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (6716436314843685737001 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6716436314843685737000 rfl
  have hInt12 : (1 : Int) * 6716436314843685737001 ≤ (2682114490150000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14740479606356314262999 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G037082P06AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (6716436314843685737001 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6716436314843685737000 rfl
  have hInt24 : (3 : Int) * 6716436314843685737001 ≤ (2682114490150000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1307606976668942788997 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS003G037082P06AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (6716436314843685737001 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6716436314843685737000 rfl
  have hInt35 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt36 : (2682114490150000000000 : Int) * 8 < (5 : Int) * 6716436314843685737001 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12125265653018428685004 rfl
  have hBridge37 : q11EdgeS003G037082P06AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS003G037082P06AtanIndex]
theorem q11EdgeS003G037082P06AtanRatio_exact : (q11EdgeS003G037082P06AtanReduced - (q11EdgeS003G037082P06AtanIndex : Rat) / 4) / (1 + q11EdgeS003G037082P06AtanReduced * ((q11EdgeS003G037082P06AtanIndex : Rat) / 4)) = q11EdgeS003G037082P06AtanRatio := by
  have hBridge1 : q11EdgeS003G037082P06AtanReduced = N3.frac (2682114490150000000000) (6716436314843685737001) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS003G037082P06AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS003G037082P06AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS003G037082P06AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G037082P06AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (6716436314843685737001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (13432872629687371474002 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((2682114490150000000000 : Int) * 2 - (1 : Int) * 6716436314843685737001) * (13432872629687371474002 : Int) = (-1352207334543685737001 : Int) * 6716436314843685737001 * 2 := rfl
  have hBridge16 : (q11EdgeS003G037082P06AtanReduced - ((q11EdgeS003G037082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (-1352207334543685737001) (13432872629687371474002) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (6716436314843685737001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (6716436314843685737001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2682114490150000000000 : Int) * (1 : Int) * (6716436314843685737001 : Int) = (1341057245075000000000 : Int) * 6716436314843685737001 * 2 := rfl
  have hBridge22 : (q11EdgeS003G037082P06AtanReduced * ((q11EdgeS003G037082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (1341057245075000000000) (6716436314843685737001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6716436314843685737001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6716436314843685737001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 6716436314843685737001 + (1341057245075000000000 : Int) * 1) * (6716436314843685737001 : Int) = (8057493559918685737001 : Int) * 1 * 6716436314843685737001 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G037082P06AtanReduced * ((q11EdgeS003G037082P06AtanIndex : Rat) / (4 : Rat)))) = N3.frac (8057493559918685737001) (6716436314843685737001) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (13432872629687371474002 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (6716436314843685737001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (16114987119837371474002 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8057493559918685737001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-1352207334543685737001 : Int) * 6716436314843685737001 * (16114987119837371474002 : Int) = (-1352207334543685737001 : Int) * 13432872629687371474002 * (8057493559918685737001 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G037082P06AtanReduced - ((q11EdgeS003G037082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G037082P06AtanReduced * ((q11EdgeS003G037082P06AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-1352207334543685737001) (16114987119837371474002) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G037082P06AtanRatio = N3.frac (-1352207334543685737001) (16114987119837371474002) := rfl
  have hInt35 : (16114987119837371474002 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (16114987119837371474002 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-1352207334543685737001 : Int) * 16114987119837371474002 = (-1352207334543685737001 : Int) * 16114987119837371474002 := rfl
  have hBridge38 : ((q11EdgeS003G037082P06AtanReduced - ((q11EdgeS003G037082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G037082P06AtanReduced * ((q11EdgeS003G037082P06AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G037082P06AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G037082P06AtanDown_exact : rdn q11EdgeS003G037082P06AtanRatio = q11EdgeS003G037082P06AtanDown := by
  have hBridge1 : q11EdgeS003G037082P06AtanRatio = N3.frac (-1352207334543685737001) (16114987119837371474002) := rfl
  have hInt2 : 0 < (16114987119837371474002 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-92259936446 : Int) * 16114987119837371474002 ≤ (-1352207334543685737001 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9530379174554118737116 rfl
  have hInt4 : (-1352207334543685737001 : Int) * 1099511627776 < ((-92259936446 : Int)+1) * 16114987119837371474002 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6584607945283252736885 rfl
  have hBridge5 : (rdn q11EdgeS003G037082P06AtanRatio) = N3.frac (-92259936446) 1099511627776 := root129_rdn_cert (-92259936446 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G037082P06AtanDown = N3.frac (-46129968223) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-92259936446 : Int) * 549755813888 = (-46129968223 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G037082P06AtanRatio) = q11EdgeS003G037082P06AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G037082P06AtanUp_exact : rup q11EdgeS003G037082P06AtanRatio = q11EdgeS003G037082P06AtanUp := by
  have hBridge1 : q11EdgeS003G037082P06AtanRatio = N3.frac (-1352207334543685737001) (16114987119837371474002) := rfl
  have hInt2 : 0 < (16114987119837371474002 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-92259936445 : Int)-1) * 16114987119837371474002 < (-1352207334543685737001 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9530379174554118737115 rfl
  have hInt4 : (-1352207334543685737001 : Int) * 1099511627776 ≤ (-92259936445 : Int) * 16114987119837371474002 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6584607945283252736886 rfl
  have hBridge5 : (rup q11EdgeS003G037082P06AtanRatio) = N3.frac (-92259936445) 1099511627776 := root129_rup_cert (-92259936445 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G037082P06AtanUp = N3.frac (-92259936445) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-92259936445 : Int) * 1099511627776 = (-92259936445 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G037082P06AtanRatio) = q11EdgeS003G037082P06AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G037082P06AtanH0 : Rat := ((8717367866920138787458931385574108650485435256589837451605186808559887420776189013456455281237131869836687150142175025157 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS003G037082P06AtanH1 : Rat := ((9596464758000236138434699613895920366127110994189269680980187009098723451455997763064740111106107 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS003G037082P06AtanH2 : Rat := ((19035947960526660555299246238459718750015139763048358036000442933921167237 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS003G037082P06AtanH3 : Rat := ((8993804830728608048110252126510020872417891228095 : Rat) / (693 * 2 ^ 156))
def q11EdgeS003G037082P06AtanH4 : Rat := ((3305394238225935322442423 : Rat) / (99 * 2 ^ 78))
def q11EdgeS003G037082P06AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G037082P06AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G037082P06AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G037082P06AtanP1 : Rat := ((2127973968254989777729 : Rat) / (1 * 2 ^ 78))
def q11EdgeS003G037082P06AtanP2 : Rat := ((4528273209570888242291856104090284824397441 : Rat) / (1 * 2 ^ 156))
def q11EdgeS003G037082P06AtanP3 : Rat := ((9636047511113322009439012676277124313552039348937293276946391489 : Rat) / (1 * 2 ^ 234))
def q11EdgeS003G037082P06AtanP4 : Rat := ((20505258260517433547132538895257389175443726707770164773783517905176204757628727348481 : Rat) / (1 * 2 ^ 312))
def q11EdgeS003G037082P06AtanP5 : Rat := ((43634655790726692044593025371568056963194364161132500423843670222561620974276253356264773846302313715779649 : Rat) / (1 * 2 ^ 390))
def q11EdgeS003G037082P06AtanP6 : Rat := ((92853411636433247655005475088898560653778537540443459951960956559181791471037228475940714730295401578089523279102312778451637121 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS003G037082P06AtanH6_exact : hsum (-q11EdgeS003G037082P06AtanDown ^ 2) 6 0 = q11EdgeS003G037082P06AtanH6 := by
  have hBridge1 : q11EdgeS003G037082P06AtanDown = N3.frac (-46129968223) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-46129968223 : Int) * (-46129968223 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2127973968254989777729 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G037082P06AtanDown * q11EdgeS003G037082P06AtanDown) = N3.frac (2127973968254989777729) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G037082P06AtanDown ^ 2) = (q11EdgeS003G037082P06AtanDown * q11EdgeS003G037082P06AtanDown) := pow_two q11EdgeS003G037082P06AtanDown
  have hBridge8 : (q11EdgeS003G037082P06AtanDown ^ 2) = N3.frac (2127973968254989777729) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G037082P06AtanDown ^ 2)) = N3.frac (-2127973968254989777729) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2127973968254989777729) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G037082P06AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G037082P06AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G037082P06AtanH5_exact : hsum (-q11EdgeS003G037082P06AtanDown ^ 2) 5 1 = q11EdgeS003G037082P06AtanH5 := by
  have hBridge1 : q11EdgeS003G037082P06AtanDown = N3.frac (-46129968223) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-46129968223 : Int) * (-46129968223 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2127973968254989777729 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G037082P06AtanDown * q11EdgeS003G037082P06AtanDown) = N3.frac (2127973968254989777729) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G037082P06AtanDown ^ 2) = (q11EdgeS003G037082P06AtanDown * q11EdgeS003G037082P06AtanDown) := pow_two q11EdgeS003G037082P06AtanDown
  have hBridge8 : (q11EdgeS003G037082P06AtanDown ^ 2) = N3.frac (2127973968254989777729) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G037082P06AtanDown ^ 2)) = N3.frac (-2127973968254989777729) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2127973968254989777729) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G037082P06AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G037082P06AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-2127973968254989777729 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G037082P06AtanDown ^ 2)) * q11EdgeS003G037082P06AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G037082P06AtanDown ^ 2)) * q11EdgeS003G037082P06AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G037082P06AtanDown ^ 2)) * q11EdgeS003G037082P06AtanH6)) = q11EdgeS003G037082P06AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G037082P06AtanDown ^ 2) 5 0 q11EdgeS003G037082P06AtanH6 q11EdgeS003G037082P06AtanH5 q11EdgeS003G037082P06AtanH6_exact hBridge33
private theorem root158SharedFracBridge_53f414a3f25699a9 : q11EdgeS003G037082P06AtanH4 = N3.frac (3305394238225935322442423) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS003G037082P06AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G037082P06AtanH4_exact : hsum (-q11EdgeS003G037082P06AtanDown ^ 2) 4 2 = q11EdgeS003G037082P06AtanH4 := by
  have hBridge1 : q11EdgeS003G037082P06AtanDown = N3.frac (-46129968223) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-46129968223 : Int) * (-46129968223 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2127973968254989777729 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G037082P06AtanDown * q11EdgeS003G037082P06AtanDown) = N3.frac (2127973968254989777729) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G037082P06AtanDown ^ 2) = (q11EdgeS003G037082P06AtanDown * q11EdgeS003G037082P06AtanDown) := pow_two q11EdgeS003G037082P06AtanDown
  have hBridge8 : (q11EdgeS003G037082P06AtanDown ^ 2) = N3.frac (2127973968254989777729) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G037082P06AtanDown ^ 2)) = N3.frac (-2127973968254989777729) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2127973968254989777729) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G037082P06AtanH4 = N3.frac (3305394238225935322442423) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_53f414a3f25699a9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G037082P06AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-2127973968254989777729 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-2127973968254989777729 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G037082P06AtanDown ^ 2)) * q11EdgeS003G037082P06AtanH5) = N3.frac (-2127973968254989777729) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-2127973968254989777729 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3305394238225935322442423 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G037082P06AtanDown ^ 2)) * q11EdgeS003G037082P06AtanH5)) = N3.frac (3305394238225935322442423) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3305394238225935322442423 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3305394238225935322442423 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G037082P06AtanDown ^ 2)) * q11EdgeS003G037082P06AtanH5)) = q11EdgeS003G037082P06AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G037082P06AtanDown ^ 2) 4 1 q11EdgeS003G037082P06AtanH5 q11EdgeS003G037082P06AtanH4 q11EdgeS003G037082P06AtanH5_exact hBridge33
private theorem root158SharedFracBridge_8721b757f2aed709 : q11EdgeS003G037082P06AtanH3 = N3.frac (8993804830728608048110252126510020872417891228095) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS003G037082P06AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G037082P06AtanH3_exact : hsum (-q11EdgeS003G037082P06AtanDown ^ 2) 3 3 = q11EdgeS003G037082P06AtanH3 := by
  have hBridge1 : q11EdgeS003G037082P06AtanDown = N3.frac (-46129968223) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-46129968223 : Int) * (-46129968223 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2127973968254989777729 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G037082P06AtanDown * q11EdgeS003G037082P06AtanDown) = N3.frac (2127973968254989777729) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G037082P06AtanDown ^ 2) = (q11EdgeS003G037082P06AtanDown * q11EdgeS003G037082P06AtanDown) := pow_two q11EdgeS003G037082P06AtanDown
  have hBridge8 : (q11EdgeS003G037082P06AtanDown ^ 2) = N3.frac (2127973968254989777729) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G037082P06AtanDown ^ 2)) = N3.frac (-2127973968254989777729) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2127973968254989777729) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G037082P06AtanH3 = N3.frac (8993804830728608048110252126510020872417891228095) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_8721b757f2aed709
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G037082P06AtanH4 = N3.frac (3305394238225935322442423) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_53f414a3f25699a9
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-2127973968254989777729 : Int) * (3305394238225935322442423 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-7033792893764822610721110845997187386170197367 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G037082P06AtanDown ^ 2)) * q11EdgeS003G037082P06AtanH4) = N3.frac (-7033792893764822610721110845997187386170197367) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-7033792893764822610721110845997187386170197367 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (8993804830728608048110252126510020872417891228095 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G037082P06AtanDown ^ 2)) * q11EdgeS003G037082P06AtanH4)) = N3.frac (8993804830728608048110252126510020872417891228095) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (8993804830728608048110252126510020872417891228095 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (8993804830728608048110252126510020872417891228095 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G037082P06AtanDown ^ 2)) * q11EdgeS003G037082P06AtanH4)) = q11EdgeS003G037082P06AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G037082P06AtanDown ^ 2) 3 2 q11EdgeS003G037082P06AtanH4 q11EdgeS003G037082P06AtanH3 q11EdgeS003G037082P06AtanH4_exact hBridge33
private theorem root158SharedFracBridge_d5eed094bdd6b8fe : q11EdgeS003G037082P06AtanH2 = N3.frac (19035947960526660555299246238459718750015139763048358036000442933921167237) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS003G037082P06AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G037082P06AtanH2_exact : hsum (-q11EdgeS003G037082P06AtanDown ^ 2) 2 4 = q11EdgeS003G037082P06AtanH2 := by
  have hBridge1 : q11EdgeS003G037082P06AtanDown = N3.frac (-46129968223) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-46129968223 : Int) * (-46129968223 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2127973968254989777729 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G037082P06AtanDown * q11EdgeS003G037082P06AtanDown) = N3.frac (2127973968254989777729) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G037082P06AtanDown ^ 2) = (q11EdgeS003G037082P06AtanDown * q11EdgeS003G037082P06AtanDown) := pow_two q11EdgeS003G037082P06AtanDown
  have hBridge8 : (q11EdgeS003G037082P06AtanDown ^ 2) = N3.frac (2127973968254989777729) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G037082P06AtanDown ^ 2)) = N3.frac (-2127973968254989777729) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2127973968254989777729) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G037082P06AtanH2 = N3.frac (19035947960526660555299246238459718750015139763048358036000442933921167237) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_d5eed094bdd6b8fe
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G037082P06AtanH3 = N3.frac (8993804830728608048110252126510020872417891228095) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_8721b757f2aed709
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-2127973968254989777729 : Int) * (8993804830728608048110252126510020872417891228095 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-19138582555356452693979402354439160835866861561590698982014842890096255 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G037082P06AtanDown ^ 2)) * q11EdgeS003G037082P06AtanH3) = N3.frac (-19138582555356452693979402354439160835866861561590698982014842890096255) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-19138582555356452693979402354439160835866861561590698982014842890096255 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19035947960526660555299246238459718750015139763048358036000442933921167237 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G037082P06AtanDown ^ 2)) * q11EdgeS003G037082P06AtanH3)) = N3.frac (19035947960526660555299246238459718750015139763048358036000442933921167237) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19035947960526660555299246238459718750015139763048358036000442933921167237 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19035947960526660555299246238459718750015139763048358036000442933921167237 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G037082P06AtanDown ^ 2)) * q11EdgeS003G037082P06AtanH3)) = q11EdgeS003G037082P06AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G037082P06AtanDown ^ 2) 2 3 q11EdgeS003G037082P06AtanH3 q11EdgeS003G037082P06AtanH2 q11EdgeS003G037082P06AtanH3_exact hBridge33
private theorem root158SharedFracBridge_3d58e1ee2dfe3bf2 : q11EdgeS003G037082P06AtanH1 = N3.frac (9596464758000236138434699613895920366127110994189269680980187009098723451455997763064740111106107) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS003G037082P06AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G037082P06AtanH1_exact : hsum (-q11EdgeS003G037082P06AtanDown ^ 2) 1 5 = q11EdgeS003G037082P06AtanH1 := by
  have hBridge1 : q11EdgeS003G037082P06AtanDown = N3.frac (-46129968223) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-46129968223 : Int) * (-46129968223 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2127973968254989777729 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G037082P06AtanDown * q11EdgeS003G037082P06AtanDown) = N3.frac (2127973968254989777729) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G037082P06AtanDown ^ 2) = (q11EdgeS003G037082P06AtanDown * q11EdgeS003G037082P06AtanDown) := pow_two q11EdgeS003G037082P06AtanDown
  have hBridge8 : (q11EdgeS003G037082P06AtanDown ^ 2) = N3.frac (2127973968254989777729) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G037082P06AtanDown ^ 2)) = N3.frac (-2127973968254989777729) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2127973968254989777729) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G037082P06AtanH1 = N3.frac (9596464758000236138434699613895920366127110994189269680980187009098723451455997763064740111106107) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_3d58e1ee2dfe3bf2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G037082P06AtanH2 = N3.frac (19035947960526660555299246238459718750015139763048358036000442933921167237) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_d5eed094bdd6b8fe
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-2127973968254989777729 : Int) * (19035947960526660555299246238459718750015139763048358036000442933921167237 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-40508001721057397370964724486238588428059800037034808429317119942931951968376593484170867064773 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G037082P06AtanDown ^ 2)) * q11EdgeS003G037082P06AtanH2) = N3.frac (-40508001721057397370964724486238588428059800037034808429317119942931951968376593484170867064773) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-40508001721057397370964724486238588428059800037034808429317119942931951968376593484170867064773 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9596464758000236138434699613895920366127110994189269680980187009098723451455997763064740111106107 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G037082P06AtanDown ^ 2)) * q11EdgeS003G037082P06AtanH2)) = N3.frac (9596464758000236138434699613895920366127110994189269680980187009098723451455997763064740111106107) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9596464758000236138434699613895920366127110994189269680980187009098723451455997763064740111106107 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9596464758000236138434699613895920366127110994189269680980187009098723451455997763064740111106107 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G037082P06AtanDown ^ 2)) * q11EdgeS003G037082P06AtanH2)) = q11EdgeS003G037082P06AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G037082P06AtanDown ^ 2) 1 4 q11EdgeS003G037082P06AtanH2 q11EdgeS003G037082P06AtanH1 q11EdgeS003G037082P06AtanH2_exact hBridge33
private theorem root158SharedFracBridge_d5a35a3ab28d0ce2 : q11EdgeS003G037082P06AtanH0 = N3.frac (8717367866920138787458931385574108650485435256589837451605186808559887420776189013456455281237131869836687150142175025157) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS003G037082P06AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G037082P06AtanH0_exact : hsum (-q11EdgeS003G037082P06AtanDown ^ 2) 0 6 = q11EdgeS003G037082P06AtanH0 := by
  have hBridge1 : q11EdgeS003G037082P06AtanDown = N3.frac (-46129968223) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-46129968223 : Int) * (-46129968223 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2127973968254989777729 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G037082P06AtanDown * q11EdgeS003G037082P06AtanDown) = N3.frac (2127973968254989777729) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G037082P06AtanDown ^ 2) = (q11EdgeS003G037082P06AtanDown * q11EdgeS003G037082P06AtanDown) := pow_two q11EdgeS003G037082P06AtanDown
  have hBridge8 : (q11EdgeS003G037082P06AtanDown ^ 2) = N3.frac (2127973968254989777729) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G037082P06AtanDown ^ 2)) = N3.frac (-2127973968254989777729) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2127973968254989777729) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G037082P06AtanH0 = N3.frac (8717367866920138787458931385574108650485435256589837451605186808559887420776189013456455281237131869836687150142175025157) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_d5a35a3ab28d0ce2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G037082P06AtanH1 = N3.frac (9596464758000236138434699613895920366127110994189269680980187009098723451455997763064740111106107) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_3d58e1ee2dfe3bf2
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-2127973968254989777729 : Int) * (9596464758000236138434699613895920366127110994189269680980187009098723451455997763064740111106107 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-20421027192300922656068547033739146929047724028580001479026736765643839271032411730772403446147022668590672988264491003 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G037082P06AtanDown ^ 2)) * q11EdgeS003G037082P06AtanH1) = N3.frac (-20421027192300922656068547033739146929047724028580001479026736765643839271032411730772403446147022668590672988264491003) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-20421027192300922656068547033739146929047724028580001479026736765643839271032411730772403446147022668590672988264491003 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8717367866920138787458931385574108650485435256589837451605186808559887420776189013456455281237131869836687150142175025157 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G037082P06AtanDown ^ 2)) * q11EdgeS003G037082P06AtanH1)) = N3.frac (8717367866920138787458931385574108650485435256589837451605186808559887420776189013456455281237131869836687150142175025157) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8717367866920138787458931385574108650485435256589837451605186808559887420776189013456455281237131869836687150142175025157 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8717367866920138787458931385574108650485435256589837451605186808559887420776189013456455281237131869836687150142175025157 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G037082P06AtanDown ^ 2)) * q11EdgeS003G037082P06AtanH1)) = q11EdgeS003G037082P06AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G037082P06AtanDown ^ 2) 0 5 q11EdgeS003G037082P06AtanH1 q11EdgeS003G037082P06AtanH0 q11EdgeS003G037082P06AtanH1_exact hBridge33
theorem q11EdgeS003G037082P06AtanP0_exact : (q11EdgeS003G037082P06AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G037082P06AtanP0 := by
  have hBridge1 : q11EdgeS003G037082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G037082P06AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_0a6fcc09da3f1062 : q11EdgeS003G037082P06AtanP1 = N3.frac (2127973968254989777729) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS003G037082P06AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G037082P06AtanP1_exact : (q11EdgeS003G037082P06AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G037082P06AtanP1 := by
  have hBridge1 : q11EdgeS003G037082P06AtanP1 = N3.frac (2127973968254989777729) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_0a6fcc09da3f1062
  have hBridge2 : q11EdgeS003G037082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G037082P06AtanDown = N3.frac (-46129968223) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-46129968223 : Int) * (-46129968223 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2127973968254989777729 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G037082P06AtanDown * q11EdgeS003G037082P06AtanDown) = N3.frac (2127973968254989777729) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G037082P06AtanDown ^ 2) = (q11EdgeS003G037082P06AtanDown * q11EdgeS003G037082P06AtanDown) := pow_two q11EdgeS003G037082P06AtanDown
  have hBridge10 : (q11EdgeS003G037082P06AtanDown ^ 2) = N3.frac (2127973968254989777729) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (2127973968254989777729 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2127973968254989777729 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G037082P06AtanP0 * (q11EdgeS003G037082P06AtanDown ^ 2)) = N3.frac (2127973968254989777729) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2127973968254989777729 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (2127973968254989777729 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G037082P06AtanP0 * (q11EdgeS003G037082P06AtanDown ^ 2)) = q11EdgeS003G037082P06AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G037082P06AtanDown ^ 2) 0 q11EdgeS003G037082P06AtanP0 q11EdgeS003G037082P06AtanP1 q11EdgeS003G037082P06AtanP0_exact hBridge19
private theorem root158SharedFracBridge_a1231882a3460176 : q11EdgeS003G037082P06AtanP2 = N3.frac (4528273209570888242291856104090284824397441) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS003G037082P06AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G037082P06AtanP2_exact : (q11EdgeS003G037082P06AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G037082P06AtanP2 := by
  have hBridge1 : q11EdgeS003G037082P06AtanP2 = N3.frac (4528273209570888242291856104090284824397441) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_a1231882a3460176
  have hBridge2 : q11EdgeS003G037082P06AtanP1 = N3.frac (2127973968254989777729) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_0a6fcc09da3f1062
  have hBridge3 : q11EdgeS003G037082P06AtanDown = N3.frac (-46129968223) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-46129968223 : Int) * (-46129968223 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2127973968254989777729 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G037082P06AtanDown * q11EdgeS003G037082P06AtanDown) = N3.frac (2127973968254989777729) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G037082P06AtanDown ^ 2) = (q11EdgeS003G037082P06AtanDown * q11EdgeS003G037082P06AtanDown) := pow_two q11EdgeS003G037082P06AtanDown
  have hBridge10 : (q11EdgeS003G037082P06AtanDown ^ 2) = N3.frac (2127973968254989777729) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2127973968254989777729 : Int) * (2127973968254989777729 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (4528273209570888242291856104090284824397441 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G037082P06AtanP1 * (q11EdgeS003G037082P06AtanDown ^ 2)) = N3.frac (4528273209570888242291856104090284824397441) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4528273209570888242291856104090284824397441 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (4528273209570888242291856104090284824397441 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G037082P06AtanP1 * (q11EdgeS003G037082P06AtanDown ^ 2)) = q11EdgeS003G037082P06AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G037082P06AtanDown ^ 2) 1 q11EdgeS003G037082P06AtanP1 q11EdgeS003G037082P06AtanP2 q11EdgeS003G037082P06AtanP1_exact hBridge19
private theorem root158SharedFracBridge_226f0aaa04c8e772 : q11EdgeS003G037082P06AtanP3 = N3.frac (9636047511113322009439012676277124313552039348937293276946391489) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS003G037082P06AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G037082P06AtanP3_exact : (q11EdgeS003G037082P06AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G037082P06AtanP3 := by
  have hBridge1 : q11EdgeS003G037082P06AtanP3 = N3.frac (9636047511113322009439012676277124313552039348937293276946391489) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_226f0aaa04c8e772
  have hBridge2 : q11EdgeS003G037082P06AtanP2 = N3.frac (4528273209570888242291856104090284824397441) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_a1231882a3460176
  have hBridge3 : q11EdgeS003G037082P06AtanDown = N3.frac (-46129968223) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-46129968223 : Int) * (-46129968223 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2127973968254989777729 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G037082P06AtanDown * q11EdgeS003G037082P06AtanDown) = N3.frac (2127973968254989777729) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G037082P06AtanDown ^ 2) = (q11EdgeS003G037082P06AtanDown * q11EdgeS003G037082P06AtanDown) := pow_two q11EdgeS003G037082P06AtanDown
  have hBridge10 : (q11EdgeS003G037082P06AtanDown ^ 2) = N3.frac (2127973968254989777729) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4528273209570888242291856104090284824397441 : Int) * (2127973968254989777729 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (9636047511113322009439012676277124313552039348937293276946391489 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G037082P06AtanP2 * (q11EdgeS003G037082P06AtanDown ^ 2)) = N3.frac (9636047511113322009439012676277124313552039348937293276946391489) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9636047511113322009439012676277124313552039348937293276946391489 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (9636047511113322009439012676277124313552039348937293276946391489 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G037082P06AtanP2 * (q11EdgeS003G037082P06AtanDown ^ 2)) = q11EdgeS003G037082P06AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G037082P06AtanDown ^ 2) 2 q11EdgeS003G037082P06AtanP2 q11EdgeS003G037082P06AtanP3 q11EdgeS003G037082P06AtanP2_exact hBridge19
private theorem root158SharedFracBridge_24aea1087ff1cefe : q11EdgeS003G037082P06AtanP4 = N3.frac (20505258260517433547132538895257389175443726707770164773783517905176204757628727348481) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS003G037082P06AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G037082P06AtanP4_exact : (q11EdgeS003G037082P06AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G037082P06AtanP4 := by
  have hBridge1 : q11EdgeS003G037082P06AtanP4 = N3.frac (20505258260517433547132538895257389175443726707770164773783517905176204757628727348481) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_24aea1087ff1cefe
  have hBridge2 : q11EdgeS003G037082P06AtanP3 = N3.frac (9636047511113322009439012676277124313552039348937293276946391489) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_226f0aaa04c8e772
  have hBridge3 : q11EdgeS003G037082P06AtanDown = N3.frac (-46129968223) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-46129968223 : Int) * (-46129968223 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2127973968254989777729 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G037082P06AtanDown * q11EdgeS003G037082P06AtanDown) = N3.frac (2127973968254989777729) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G037082P06AtanDown ^ 2) = (q11EdgeS003G037082P06AtanDown * q11EdgeS003G037082P06AtanDown) := pow_two q11EdgeS003G037082P06AtanDown
  have hBridge10 : (q11EdgeS003G037082P06AtanDown ^ 2) = N3.frac (2127973968254989777729) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (9636047511113322009439012676277124313552039348937293276946391489 : Int) * (2127973968254989777729 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (20505258260517433547132538895257389175443726707770164773783517905176204757628727348481 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G037082P06AtanP3 * (q11EdgeS003G037082P06AtanDown ^ 2)) = N3.frac (20505258260517433547132538895257389175443726707770164773783517905176204757628727348481) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (20505258260517433547132538895257389175443726707770164773783517905176204757628727348481 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (20505258260517433547132538895257389175443726707770164773783517905176204757628727348481 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G037082P06AtanP3 * (q11EdgeS003G037082P06AtanDown ^ 2)) = q11EdgeS003G037082P06AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G037082P06AtanDown ^ 2) 3 q11EdgeS003G037082P06AtanP3 q11EdgeS003G037082P06AtanP4 q11EdgeS003G037082P06AtanP3_exact hBridge19
private theorem root158SharedFracBridge_18ea25e33cf76ec0 : q11EdgeS003G037082P06AtanP5 = N3.frac (43634655790726692044593025371568056963194364161132500423843670222561620974276253356264773846302313715779649) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS003G037082P06AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G037082P06AtanP5_exact : (q11EdgeS003G037082P06AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G037082P06AtanP5 := by
  have hBridge1 : q11EdgeS003G037082P06AtanP5 = N3.frac (43634655790726692044593025371568056963194364161132500423843670222561620974276253356264773846302313715779649) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_18ea25e33cf76ec0
  have hBridge2 : q11EdgeS003G037082P06AtanP4 = N3.frac (20505258260517433547132538895257389175443726707770164773783517905176204757628727348481) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_24aea1087ff1cefe
  have hBridge3 : q11EdgeS003G037082P06AtanDown = N3.frac (-46129968223) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-46129968223 : Int) * (-46129968223 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2127973968254989777729 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G037082P06AtanDown * q11EdgeS003G037082P06AtanDown) = N3.frac (2127973968254989777729) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G037082P06AtanDown ^ 2) = (q11EdgeS003G037082P06AtanDown * q11EdgeS003G037082P06AtanDown) := pow_two q11EdgeS003G037082P06AtanDown
  have hBridge10 : (q11EdgeS003G037082P06AtanDown ^ 2) = N3.frac (2127973968254989777729) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (20505258260517433547132538895257389175443726707770164773783517905176204757628727348481 : Int) * (2127973968254989777729 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (43634655790726692044593025371568056963194364161132500423843670222561620974276253356264773846302313715779649 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G037082P06AtanP4 * (q11EdgeS003G037082P06AtanDown ^ 2)) = N3.frac (43634655790726692044593025371568056963194364161132500423843670222561620974276253356264773846302313715779649) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (43634655790726692044593025371568056963194364161132500423843670222561620974276253356264773846302313715779649 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (43634655790726692044593025371568056963194364161132500423843670222561620974276253356264773846302313715779649 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G037082P06AtanP4 * (q11EdgeS003G037082P06AtanDown ^ 2)) = q11EdgeS003G037082P06AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G037082P06AtanDown ^ 2) 4 q11EdgeS003G037082P06AtanP4 q11EdgeS003G037082P06AtanP5 q11EdgeS003G037082P06AtanP4_exact hBridge19
private theorem root158SharedFracBridge_8f8b6dbe648a7166 : q11EdgeS003G037082P06AtanP6 = N3.frac (92853411636433247655005475088898560653778537540443459951960956559181791471037228475940714730295401578089523279102312778451637121) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS003G037082P06AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G037082P06AtanP6_exact : (q11EdgeS003G037082P06AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G037082P06AtanP6 := by
  have hBridge1 : q11EdgeS003G037082P06AtanP6 = N3.frac (92853411636433247655005475088898560653778537540443459951960956559181791471037228475940714730295401578089523279102312778451637121) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_8f8b6dbe648a7166
  have hBridge2 : q11EdgeS003G037082P06AtanP5 = N3.frac (43634655790726692044593025371568056963194364161132500423843670222561620974276253356264773846302313715779649) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_18ea25e33cf76ec0
  have hBridge3 : q11EdgeS003G037082P06AtanDown = N3.frac (-46129968223) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-46129968223 : Int) * (-46129968223 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2127973968254989777729 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G037082P06AtanDown * q11EdgeS003G037082P06AtanDown) = N3.frac (2127973968254989777729) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G037082P06AtanDown ^ 2) = (q11EdgeS003G037082P06AtanDown * q11EdgeS003G037082P06AtanDown) := pow_two q11EdgeS003G037082P06AtanDown
  have hBridge10 : (q11EdgeS003G037082P06AtanDown ^ 2) = N3.frac (2127973968254989777729) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (43634655790726692044593025371568056963194364161132500423843670222561620974276253356264773846302313715779649 : Int) * (2127973968254989777729 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (92853411636433247655005475088898560653778537540443459951960956559181791471037228475940714730295401578089523279102312778451637121 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G037082P06AtanP5 * (q11EdgeS003G037082P06AtanDown ^ 2)) = N3.frac (92853411636433247655005475088898560653778537540443459951960956559181791471037228475940714730295401578089523279102312778451637121) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (92853411636433247655005475088898560653778537540443459951960956559181791471037228475940714730295401578089523279102312778451637121 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (92853411636433247655005475088898560653778537540443459951960956559181791471037228475940714730295401578089523279102312778451637121 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G037082P06AtanP5 * (q11EdgeS003G037082P06AtanDown ^ 2)) = q11EdgeS003G037082P06AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G037082P06AtanDown ^ 2) 5 q11EdgeS003G037082P06AtanP5 q11EdgeS003G037082P06AtanP6 q11EdgeS003G037082P06AtanP5_exact hBridge19
def q11EdgeS003G037082P06AtanSeries : QI := ⟨((-1579979830168249173350842501469719039871481501338479598360115500856754584577445260288398748953719500719611006909054573303872530991885428974942558511846668887 : Rat) / (45045 * 2 ^ 507)), ((-1579979830151054064683384135021006345053904675076884695149248564804914857705788744579558075034695585623629918648281305078604936068313665734231307220553024937 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS003G037082P06AtanShifted : QI := ⟨((683852439636894178706382545954392420727587884941598779351858017485464606357379714662736177839896069786568522517095353519827958190870227724052341779012705225976444325600089 : Rat) / (4295825958251953125 * 2 ^ 507)), ((136770487927706806411715885088860050646486969285835159642701917410347334649471771518121474122303976901679107709830475759553396267146043454274987013112943879398077399117243 : Rat) / (859165191650390625 * 2 ^ 507))⟩
def q11EdgeS003G037082P06AtanPositive : QI := ⟨((428692719554238919417702294302385028868391761523049766086980268299433357591365671172518319522712804140476088237382734553196340438413822156250007419958710030354972399030853 : Rat) / (859165191650390625 * 2 ^ 507)), ((2143463597772834450449707977462567944530811148124651972576069429676964846878196345206227582063596561335139885277370377777737967200120381053585459446471870934732602487727271 : Rat) / (4295825958251953125 * 2 ^ 507))⟩
def q11EdgeS003G037082P06AtanValue : QI := ⟨((81835450329 : Rat) / 68719476736), ((654683602633 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_61e4bd7181040d20 : q11EdgeS003G037082P06AtanSeries.lo = N3.frac (-1579979830168249173350842501469719039871481501338479598360115500856754584577445260288398748953719500719611006909054573303872530991885428974942558511846668887) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G037082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ff01e71c567cbba0 : q11EdgeS003G037082P06AtanSeries.hi = N3.frac (-1579979830151054064683384135021006345053904675076884695149248564804914857705788744579558075034695585623629918648281305078604936068313665734231307220553024937) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G037082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G037082P06AtanSeries_exact : atser q11EdgeS003G037082P06AtanRatio = q11EdgeS003G037082P06AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G037082P06AtanRatio q11EdgeS003G037082P06AtanDown q11EdgeS003G037082P06AtanUp q11EdgeS003G037082P06AtanH0 q11EdgeS003G037082P06AtanP6 q11EdgeS003G037082P06AtanSeries
    q11EdgeS003G037082P06AtanDown_exact q11EdgeS003G037082P06AtanUp_exact q11EdgeS003G037082P06AtanH0_exact q11EdgeS003G037082P06AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G037082P06AtanDown = N3.frac (-46129968223) (549755813888) := rfl
  have hBridge5 : q11EdgeS003G037082P06AtanUp = N3.frac (-92259936445) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G037082P06AtanH0 = N3.frac (8717367866920138787458931385574108650485435256589837451605186808559887420776189013456455281237131869836687150142175025157) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_d5a35a3ab28d0ce2
  have hBridge7 : q11EdgeS003G037082P06AtanP6 = N3.frac (92853411636433247655005475088898560653778537540443459951960956559181791471037228475940714730295401578089523279102312778451637121) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_8f8b6dbe648a7166
  have hInt8 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-46129968223 : Int) * 1 < (0 : Int) * 549755813888 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 46129968222 rfl
  have hBridge11 : q11EdgeS003G037082P06AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-46129968223 : Int) * (8717367866920138787458931385574108650485435256589837451605186808559887420776189013456455281237131869836687150142175025157 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (-402131902689227295144230255734070992658442541910813052987282567820846391112863029185788001517689421283226950435650963842596635586011 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G037082P06AtanDown * q11EdgeS003G037082P06AtanH0) = N3.frac (-402131902689227295144230255734070992658442541910813052987282567820846391112863029185788001517689421283226950435650963842596635586011) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS003G037082P06AtanDown) = N3.frac (46129968223) (549755813888) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-46129968223) (549755813888))
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (46129968223 : Int) * (92853411636433247655005475088898560653778537540443459951960956559181791471037228475940714730295401578089523279102312778451637121 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (4283324928185804143386091832741908703029242041620069384912132032611739459439159774445135890540434890200293761914208448435780859534057205983 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS003G037082P06AtanDown) * q11EdgeS003G037082P06AtanP6) = N3.frac (4283324928185804143386091832741908703029242041620069384912132032611739459439159774445135890540434890200293761914208448435780859534057205983) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (4283324928185804143386091832741908703029242041620069384912132032611739459439159774445135890540434890200293761914208448435780859534057205983 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (4283324928185804143386091832741908703029242041620069384912132032611739459439159774445135890540434890200293761914208448435780859534057205983 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS003G037082P06AtanDown) * q11EdgeS003G037082P06AtanP6) / (13 : Rat)) = N3.frac (4283324928185804143386091832741908703029242041620069384912132032611739459439159774445135890540434890200293761914208448435780859534057205983) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-402131902689227295144230255734070992658442541910813052987282567820846391112863029185788001517689421283226950435650963842596635586011 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (4283324928185804143386091832741908703029242041620069384912132032611739459439159774445135890540434890200293761914208448435780859534057205983 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (-1579979830168249173350842501469719039871481501338479598360115500856754584577445260288398748953719500719611006909054573303872530991885428974942558511846668887 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS003G037082P06AtanDown * q11EdgeS003G037082P06AtanH0) - (((-q11EdgeS003G037082P06AtanDown) * q11EdgeS003G037082P06AtanP6) / (13 : Rat))) = N3.frac (-1579979830168249173350842501469719039871481501338479598360115500856754584577445260288398748953719500719611006909054573303872530991885428974942558511846668887) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-402131902689227295144230255734070992658442541910813052987282567820846391112863029185788001517689421283226950435650963842596635586011 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (4283324928185804143386091832741908703029242041620069384912132032611739459439159774445135890540434890200293761914208448435780859534057205983 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (-1579979830168219489909090173847005374255080599911167605712767073775917143502459260933944835576482595927889561695265485268102465527337769013585987495409206697 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS003G037082P06AtanDown * q11EdgeS003G037082P06AtanH0) + (((-q11EdgeS003G037082P06AtanDown) * q11EdgeS003G037082P06AtanP6) / (13 : Rat))) = N3.frac (-1579979830168219489909090173847005374255080599911167605712767073775917143502459260933944835576482595927889561695265485268102465527337769013585987495409206697) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-92259936445 : Int) * 549755813888 - (-46129968223 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge44 : (q11EdgeS003G037082P06AtanUp - q11EdgeS003G037082P06AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-1579979830168219489909090173847005374255080599911167605712767073775917143502459260933944835576482595927889561695265485268102465527337769013585987495409206697 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 507 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (-1579979830151054064683384135021006345053904675076884695149248564804914857705788744579558075034695585623629918648281305078604936068313665734231307220553024937 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS003G037082P06AtanDown * q11EdgeS003G037082P06AtanH0) + (((-q11EdgeS003G037082P06AtanDown) * q11EdgeS003G037082P06AtanP6) / (13 : Rat))) + (q11EdgeS003G037082P06AtanUp - q11EdgeS003G037082P06AtanDown)) = N3.frac (-1579979830151054064683384135021006345053904675076884695149248564804914857705788744579558075034695585623629918648281305078604936068313665734231307220553024937) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS003G037082P06AtanSeries.lo = N3.frac (-1579979830168249173350842501469719039871481501338479598360115500856754584577445260288398748953719500719611006909054573303872530991885428974942558511846668887) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_61e4bd7181040d20
  have hBridge53 : q11EdgeS003G037082P06AtanSeries.hi = N3.frac (-1579979830151054064683384135021006345053904675076884695149248564804914857705788744579558075034695585623629918648281305078604936068313665734231307220553024937) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ff01e71c567cbba0
  have hInt54 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-1579979830168249173350842501469719039871481501338479598360115500856754584577445260288398748953719500719611006909054573303872530991885428974942558511846668887 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (-1579979830168249173350842501469719039871481501338479598360115500856754584577445260288398748953719500719611006909054573303872530991885428974942558511846668887 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS003G037082P06AtanDown * q11EdgeS003G037082P06AtanH0) - (((-q11EdgeS003G037082P06AtanDown) * q11EdgeS003G037082P06AtanP6) / (13 : Rat))) = q11EdgeS003G037082P06AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-1579979830151054064683384135021006345053904675076884695149248564804914857705788744579558075034695585623629918648281305078604936068313665734231307220553024937 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (-1579979830151054064683384135021006345053904675076884695149248564804914857705788744579558075034695585623629918648281305078604936068313665734231307220553024937 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS003G037082P06AtanDown * q11EdgeS003G037082P06AtanH0) + (((-q11EdgeS003G037082P06AtanDown) * q11EdgeS003G037082P06AtanP6) / (13 : Rat))) + (q11EdgeS003G037082P06AtanUp - q11EdgeS003G037082P06AtanDown)) = q11EdgeS003G037082P06AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_398ccadf2db9576a : q11EdgeS003G037082P06AtanShifted.lo = N3.frac (683852439636894178706382545954392420727587884941598779351858017485464606357379714662736177839896069786568522517095353519827958190870227724052341779012705225976444325600089) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G037082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1d06d5ccdb54717e : q11EdgeS003G037082P06AtanShifted.hi = N3.frac (136770487927706806411715885088860050646486969285835159642701917410347334649471771518121474122303976901679107709830475759553396267146043454274987013112943879398077399117243) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G037082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G037082P06AtanShifted_exact : atanS q11EdgeS003G037082P06AtanReduced = q11EdgeS003G037082P06AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G037082P06AtanReduced q11EdgeS003G037082P06AtanRatio q11EdgeS003G037082P06AtanIndex q11EdgeS003G037082P06AtanSeries q11EdgeS003G037082P06AtanShifted
    q11EdgeS003G037082P06AtanIndex_exact q11EdgeS003G037082P06AtanRatio_exact q11EdgeS003G037082P06AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G037082P06AtanSeries.lo = N3.frac (-1579979830168249173350842501469719039871481501338479598360115500856754584577445260288398748953719500719611006909054573303872530991885428974942558511846668887) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_61e4bd7181040d20
  have hBridge9 : q11EdgeS003G037082P06AtanSeries.hi = N3.frac (-1579979830151054064683384135021006345053904675076884695149248564804914857705788744579558075034695585623629918648281305078604936068313665734231307220553024937) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ff01e71c567cbba0
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((463647609000806116214 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (-1579979830168249173350842501469719039871481501338479598360115500856754584577445260288398748953719500719611006909054573303872530991885428974942558511846668887 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (683852439636894178706382545954392420727587884941598779351858017485464606357379714662736177839896069786568522517095353519827958190870227724052341779012705225976444325600089 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS003G037082P06AtanSeries.lo) = N3.frac (683852439636894178706382545954392420727587884941598779351858017485464606357379714662736177839896069786568522517095353519827958190870227724052341779012705225976444325600089) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt18 : ((463647609000806116215 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (-1579979830151054064683384135021006345053904675076884695149248564804914857705788744579558075034695585623629918648281305078604936068313665734231307220553024937 : Int) * 1000000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (136770487927706806411715885088860050646486969285835159642701917410347334649471771518121474122303976901679107709830475759553396267146043454274987013112943879398077399117243 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS003G037082P06AtanSeries.hi) = N3.frac (136770487927706806411715885088860050646486969285835159642701917410347334649471771518121474122303976901679107709830475759553396267146043454274987013112943879398077399117243) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G037082P06AtanShifted.lo = N3.frac (683852439636894178706382545954392420727587884941598779351858017485464606357379714662736177839896069786568522517095353519827958190870227724052341779012705225976444325600089) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_398ccadf2db9576a
  have hBridge21 : q11EdgeS003G037082P06AtanShifted.hi = N3.frac (136770487927706806411715885088860050646486969285835159642701917410347334649471771518121474122303976901679107709830475759553396267146043454274987013112943879398077399117243) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_1d06d5ccdb54717e
  have hInt22 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (683852439636894178706382545954392420727587884941598779351858017485464606357379714662736177839896069786568522517095353519827958190870227724052341779012705225976444325600089 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (683852439636894178706382545954392420727587884941598779351858017485464606357379714662736177839896069786568522517095353519827958190870227724052341779012705225976444325600089 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS003G037082P06AtanSeries.lo) = q11EdgeS003G037082P06AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt27 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt28 : (136770487927706806411715885088860050646486969285835159642701917410347334649471771518121474122303976901679107709830475759553396267146043454274987013112943879398077399117243 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (136770487927706806411715885088860050646486969285835159642701917410347334649471771518121474122303976901679107709830475759553396267146043454274987013112943879398077399117243 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS003G037082P06AtanSeries.hi) = q11EdgeS003G037082P06AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G037082P06AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_640155dcf532ba37 : q11EdgeS003G037082P06AtanPositive.lo = N3.frac (428692719554238919417702294302385028868391761523049766086980268299433357591365671172518319522712804140476088237382734553196340438413822156250007419958710030354972399030853) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G037082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_3f891945c52c3503 : q11EdgeS003G037082P06AtanPositive.hi = N3.frac (2143463597772834450449707977462567944530811148124651972576069429676964846878196345206227582063596561335139885277370377777737967200120381053585459446471870934732602487727271) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G037082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G037082P06AtanPositive_exact : atanP q11EdgeS003G037082P06AtanMagnitude = q11EdgeS003G037082P06AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G037082P06AtanMagnitude q11EdgeS003G037082P06AtanReduced q11EdgeS003G037082P06AtanShifted q11EdgeS003G037082P06AtanPositive
    q11EdgeS003G037082P06AtanReduced_exact q11EdgeS003G037082P06AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G037082P06AtanMagnitude = N3.frac (6716436314843685737001) (2682114490150000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (2682114490150000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2682114490149999999999 rfl
  have hInt7 : (1 : Int) * 2682114490150000000000 < (6716436314843685737001 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4034321824693685737000 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G037082P06AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G037082P06AtanShifted.lo = N3.frac (683852439636894178706382545954392420727587884941598779351858017485464606357379714662736177839896069786568522517095353519827958190870227724052341779012705225976444325600089) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_398ccadf2db9576a
  have hBridge24 : q11EdgeS003G037082P06AtanShifted.hi = N3.frac (136770487927706806411715885088860050646486969285835159642701917410347334649471771518121474122303976901679107709830475759553396267146043454274987013112943879398077399117243) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_1d06d5ccdb54717e
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt32 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) - (136770487927706806411715885088860050646486969285835159642701917410347334649471771518121474122303976901679107709830475759553396267146043454274987013112943879398077399117243 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (428692719554238919417702294302385028868391761523049766086980268299433357591365671172518319522712804140476088237382734553196340438413822156250007419958710030354972399030853 : Int) * 100000000000000000000 * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G037082P06AtanShifted.hi) = N3.frac (428692719554238919417702294302385028868391761523049766086980268299433357591365671172518319522712804140476088237382734553196340438413822156250007419958710030354972399030853) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) - (683852439636894178706382545954392420727587884941598779351858017485464606357379714662736177839896069786568522517095353519827958190870227724052341779012705225976444325600089 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (2143463597772834450449707977462567944530811148124651972576069429676964846878196345206227582063596561335139885277370377777737967200120381053585459446471870934732602487727271 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G037082P06AtanShifted.lo) = N3.frac (2143463597772834450449707977462567944530811148124651972576069429676964846878196345206227582063596561335139885277370377777737967200120381053585459446471870934732602487727271) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G037082P06AtanPositive.lo = N3.frac (428692719554238919417702294302385028868391761523049766086980268299433357591365671172518319522712804140476088237382734553196340438413822156250007419958710030354972399030853) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_640155dcf532ba37
  have hBridge46 : q11EdgeS003G037082P06AtanPositive.hi = N3.frac (2143463597772834450449707977462567944530811148124651972576069429676964846878196345206227582063596561335139885277370377777737967200120381053585459446471870934732602487727271) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_3f891945c52c3503
  have hInt47 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (428692719554238919417702294302385028868391761523049766086980268299433357591365671172518319522712804140476088237382734553196340438413822156250007419958710030354972399030853 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (428692719554238919417702294302385028868391761523049766086980268299433357591365671172518319522712804140476088237382734553196340438413822156250007419958710030354972399030853 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G037082P06AtanShifted.hi) = q11EdgeS003G037082P06AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (2143463597772834450449707977462567944530811148124651972576069429676964846878196345206227582063596561335139885277370377777737967200120381053585459446471870934732602487727271 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (2143463597772834450449707977462567944530811148124651972576069429676964846878196345206227582063596561335139885277370377777737967200120381053585459446471870934732602487727271 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G037082P06AtanShifted.lo) = q11EdgeS003G037082P06AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G037082P06AtanValue_exact : atanI q11EdgeS003G037082P06AtanArgument = q11EdgeS003G037082P06AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G037082P06AtanArgument q11EdgeS003G037082P06AtanMagnitude q11EdgeS003G037082P06AtanPositive q11EdgeS003G037082P06AtanValue
    q11EdgeS003G037082P06AtanMagnitude_exact q11EdgeS003G037082P06AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G037082P06AtanArgument = N3.frac (6716436314843685737001) (2682114490150000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (2682114490150000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2682114490149999999999 rfl
  have hInt7 : (0 : Int) * 2682114490150000000000 ≤ (6716436314843685737001 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6716436314843685737001 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G037082P06AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G037082P06AtanPositive.lo = N3.frac (428692719554238919417702294302385028868391761523049766086980268299433357591365671172518319522712804140476088237382734553196340438413822156250007419958710030354972399030853) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_640155dcf532ba37
  have hBridge10 : q11EdgeS003G037082P06AtanPositive.hi = N3.frac (2143463597772834450449707977462567944530811148124651972576069429676964846878196345206227582063596561335139885277370377777737967200120381053585459446471870934732602487727271) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_3f891945c52c3503
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1309367205264 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) ≤ (428692719554238919417702294302385028868391761523049766086980268299433357591365671172518319522712804140476088237382734553196340438413822156250007419958710030354972399030853 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 301968697550031544124169600255206022861881455641796963468435538627663885399339568536977348614679987749238155986240859016798785427615166377616878851321273553964986875772928 rfl
  have hInt13 : (428692719554238919417702294302385028868391761523049766086980268299433357591365671172518319522712804140476088237382734553196340438413822156250007419958710030354972399030853 : Int) * 1099511627776 < ((1309367205264 : Int)+1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 58016360879367163236045560617838908318779288899242717787118318002927781737009467900319773721307201603451518541410369983714376977437098100135034052153926446035013124227071 rfl
  have hBridge14 : (rdn q11EdgeS003G037082P06AtanPositive.lo) = N3.frac (1309367205264) 1099511627776 := root129_rdn_cert (1309367205264 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1309367205266 : Int)-1) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) < (2143463597772834450449707977462567944530811148124651972576069429676964846878196345206227582063596561335139885277370377777737967200120381053585459446471870934732602487727271 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1512956034086279316614707746090562581207377405348613027660077133583837843236375749561904018687661394517657922022536305649910037912853554960051100459386416577758799956279295 rfl
  have hInt17 : (2143463597772834450449707977462567944530811148124651972576069429676964846878196345206227582063596561335139885277370377777737967200120381053585459446471870934732602487727271 : Int) * 1099511627776 ≤ (1309367205266 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 286969258060714220186368058274662074695926317356585378617692149569120492445369432624581592992274552245790450615719839352655774112407767428708464057989583422241200043720704 rfl
  have hBridge18 : (rup q11EdgeS003G037082P06AtanPositive.hi) = N3.frac (1309367205266) 1099511627776 := root129_rup_cert (1309367205266 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G037082P06AtanValue.lo = N3.frac (81835450329) (68719476736) := rfl
  have hBridge20 : q11EdgeS003G037082P06AtanValue.hi = N3.frac (654683602633) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1309367205264 : Int) * 68719476736 = (81835450329 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G037082P06AtanPositive.lo) = q11EdgeS003G037082P06AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1309367205266 : Int) * 549755813888 = (654683602633 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G037082P06AtanPositive.hi) = q11EdgeS003G037082P06AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G037082P06 : EV := ⟨⟨((-292296556405 : Rat) / 1099511627776), ((-146148278201 : Rat) / 549755813888)⟩, ⟨((347096438471 : Rat) / 1099511627776), ((43387054809 : Rat) / 137438953472)⟩, ⟨((81835450329 : Rat) / 68719476736), ((654683602633 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS003G037082P06AtU_exact : edge q11EdgeS003G037082P06U q11EdgeS003G037082Y = q11EdgeS003G037082P06 := by
  refine q11Edge082_exact q11EdgeS003G037082P06U q11EdgeS003G037082Y q11EdgeS003G037082P06LogArgument q11EdgeS003G037082P06AtanArgument q11EdgeS003G037082P06LogValue q11EdgeS003G037082P06AtanValue q11EdgeS003G037082P06
    q11EdgeS003G037082P06LogArgument_exact q11EdgeS003G037082P06AtanArgument_exact q11EdgeS003G037082P06LogValue_exact q11EdgeS003G037082P06AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G037082P06U = N3.frac (6716436314843685737001) (5274355490485406245000) := rfl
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
  have hInt18 : (0 : Int) * 5274355490485406245000 ≤ (6716436314843685737001 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6716436314843685737001 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G037082P06U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1054871098097081249 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1054871098097081248 rfl
  have hInt22 : (0 : Int) * 1054871098097081249 ≤ (536422898030000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 536422898030000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G037082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G037082P06LogValue.lo = N3.frac (347096438471) (549755813888) := rfl
  have hBridge25 : q11EdgeS003G037082P06LogValue.hi = N3.frac (43387054809) (68719476736) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (347096438471 : Int) * (1099511627776 : Int) = (347096438471 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G037082P06LogValue.lo) = N3.frac (347096438471) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (43387054809 : Int) * (137438953472 : Int) = (43387054809 : Int) * 2 * 68719476736 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G037082P06LogValue.hi) = N3.frac (43387054809) (137438953472) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G037082P06AtanValue.lo = N3.frac (81835450329) (68719476736) := rfl
  have hBridge37 : q11EdgeS003G037082P06AtanValue.hi = N3.frac (654683602633) (549755813888) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((347096438471 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-752415189305 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G037082P06LogValue.lo) - (1 : Rat)) = N3.frac (-752415189305) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5274355490485406245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1159843038162578380162517172224000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (6716436314843685737001 : Int) * (-752415189305 : Int) * (1159843038162578380162517172224000 : Int) = (-1010709740257617677057907171594861 : Int) * 5274355490485406245000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS003G037082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G037082P06LogValue.lo) - (1 : Rat))) = N3.frac (-1010709740257617677057907171594861) (1159843038162578380162517172224000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1054871098097081249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (566329608477821474688729088 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (536422898030000000 : Int) * (81835450329 : Int) * (566329608477821474688729088 : Int) = (342956323649002319936484375 : Int) * 1054871098097081249 * 68719476736 := rfl
  have hBridge52 : (q11EdgeS003G037082Y * q11EdgeS003G037082P06AtanValue.lo) = N3.frac (342956323649002319936484375) (566329608477821474688729088) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1159843038162578380162517172224000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (566329608477821474688729088 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (1159843038162578380162517172224000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-1010709740257617677057907171594861 : Int) * 566329608477821474688729088 + (342956323649002319936484375 : Int) * 1159843038162578380162517172224000) * (1159843038162578380162517172224000 : Int) = (-308335189424460925827987171594861 : Int) * 1159843038162578380162517172224000 * 566329608477821474688729088 := rfl
  have hBridge57 : ((q11EdgeS003G037082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G037082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS003G037082Y * q11EdgeS003G037082P06AtanValue.lo)) = N3.frac (-308335189424460925827987171594861) (1159843038162578380162517172224000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((43387054809 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (-94051898663 : Int) * 137438953472 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G037082P06LogValue.hi) - (1 : Rat)) = N3.frac (-94051898663) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5274355490485406245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (724901898851611487601573232640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (6716436314843685737001 : Int) * (-94051898663 : Int) * (724901898851611487601573232640000 : Int) = (-631693587660171493621836521529663 : Int) * 5274355490485406245000 * 137438953472 := rfl
  have hBridge67 : (q11EdgeS003G037082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G037082P06LogValue.hi) - (1 : Rat))) = N3.frac (-631693587660171493621836521529663) (724901898851611487601573232640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1054871098097081249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4530636867822571797509832704 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (536422898030000000 : Int) * (654683602633 : Int) * (4530636867822571797509832704 : Int) = (2743650589196209363382734375 : Int) * 1054871098097081249 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS003G037082Y * q11EdgeS003G037082P06AtanValue.hi) = N3.frac (2743650589196209363382734375) (4530636867822571797509832704) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (724901898851611487601573232640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4530636867822571797509832704 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (724901898851611487601573232640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-631693587660171493621836521529663 : Int) * 4530636867822571797509832704 + (2743650589196209363382734375 : Int) * 724901898851611487601573232640000) * (724901898851611487601573232640000 : Int) = (-192709493388777995480599021529663 : Int) * 724901898851611487601573232640000 * 4530636867822571797509832704 := rfl
  have hBridge77 : ((q11EdgeS003G037082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G037082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS003G037082Y * q11EdgeS003G037082P06AtanValue.hi)) = N3.frac (-192709493388777995480599021529663) (724901898851611487601573232640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1159843038162578380162517172224000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-292296556405 : Int) * 1159843038162578380162517172224000 ≤ (-308335189424460925827987171594861 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 524325908968558079841667188260864 rfl
  have hInt80 : (-308335189424460925827987171594861 : Int) * 1099511627776 < ((-292296556405 : Int)+1) * 1159843038162578380162517172224000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 635517129194020300320849983963135 rfl
  have hBridge81 : (rdn ((q11EdgeS003G037082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G037082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS003G037082Y * q11EdgeS003G037082P06AtanValue.lo))) = N3.frac (-292296556405) 1099511627776 := root129_rdn_cert (-292296556405 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (724901898851611487601573232640000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-292296556402 : Int)-1) * 724901898851611487601573232640000 < (-192709493388777995480599021529663 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 538253890812183996260165995200511 rfl
  have hInt84 : (-192709493388777995480599021529663 : Int) * 1099511627776 ≤ (-292296556402 : Int) * 724901898851611487601573232640000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 186648008039427491341407237439488 rfl
  have hBridge85 : (rup ((q11EdgeS003G037082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G037082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS003G037082Y * q11EdgeS003G037082P06AtanValue.hi))) = N3.frac (-292296556402) 1099511627776 := root129_rup_cert (-292296556402 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G037082P06.g.lo = N3.frac (-292296556405) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-292296556405 : Int) * 1099511627776 = (-292296556405 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G037082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G037082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS003G037082Y * q11EdgeS003G037082P06AtanValue.lo))) = q11EdgeS003G037082P06.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G037082P06.g.hi = N3.frac (-146148278201) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-292296556402 : Int) * 549755813888 = (-146148278201 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G037082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G037082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS003G037082Y * q11EdgeS003G037082P06AtanValue.hi))) = q11EdgeS003G037082P06.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G037082P06.l.lo = N3.frac (347096438471) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (347096438471 : Int) * 1099511627776 = (347096438471 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G037082P06LogValue.lo) = q11EdgeS003G037082P06.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G037082P06.l.hi = N3.frac (43387054809) (137438953472) := rfl
  have hInt102 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (43387054809 : Int) * 137438953472 = (43387054809 : Int) * 137438953472 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G037082P06LogValue.hi) = q11EdgeS003G037082P06.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G037082P06.a.lo = N3.frac (81835450329) (68719476736) := rfl
  have hInt107 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (81835450329 : Int) * 68719476736 = (81835450329 : Int) * 68719476736 := rfl
  have hBridge110 : q11EdgeS003G037082P06AtanValue.lo = q11EdgeS003G037082P06.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G037082P06.a.hi = N3.frac (654683602633) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (654683602633 : Int) * 549755813888 = (654683602633 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS003G037082P06AtanValue.hi = q11EdgeS003G037082P06.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G037082P06_exact : edge (q11EdgeS003G037082X - pinnedEdge 6) q11EdgeS003G037082Y = q11EdgeS003G037082P06 := by
  rw [q11EdgeS003G037082P06U_exact]
  exact q11EdgeS003G037082P06AtU_exact

end Li2Lean.P0.Q11Data
end
