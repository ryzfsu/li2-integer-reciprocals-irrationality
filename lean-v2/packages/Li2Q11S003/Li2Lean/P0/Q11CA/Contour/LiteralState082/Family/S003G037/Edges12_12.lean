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
def q11EdgeS003G037082F03U : Rat := ((30451036022028013839501 : Rat) / 5274355490485406245000)
def q11EdgeS003G037082F03LogArgument : Rat := ((934459332953120279802542239785247587787929001 : Rat) / 27818825840013550286627689322685000025000000)
def q11EdgeS003G037082F03AtanArgument : Rat := ((30451036022028013839501 : Rat) / 2682114490150000000000)
theorem q11EdgeS003G037082F03U_exact : q11EdgeS003G037082X + frequencyEdge 3 = q11EdgeS003G037082F03U := by
  have hBridge1 : q11EdgeS003G037082X = N3.frac (11990791805329091982001) (5274355490485406245000) := rfl
  have hBridge2 : frequencyEdge 3 = N3.frac (7) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5274355490485406245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5274355490485406245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((11990791805329091982001 : Int) * 2 + (7 : Int) * 5274355490485406245000) * (5274355490485406245000 : Int) = (30451036022028013839501 : Int) * 5274355490485406245000 * 2 := rfl
  have hBridge7 : (q11EdgeS003G037082X + frequencyEdge 3) = N3.frac (30451036022028013839501) (5274355490485406245000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G037082F03U = N3.frac (30451036022028013839501) (5274355490485406245000) := rfl
  have hInt9 : (5274355490485406245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5274355490485406245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (30451036022028013839501 : Int) * 5274355490485406245000 = (30451036022028013839501 : Int) * 5274355490485406245000 := rfl
  have hBridge12 : (q11EdgeS003G037082X + frequencyEdge 3) = q11EdgeS003G037082F03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G037082F03LogArgument_exact : q11EdgeS003G037082F03U ^ 2 + q11EdgeS003G037082Y ^ 2 = q11EdgeS003G037082F03LogArgument := by
  have hBridge1 : q11EdgeS003G037082F03U = N3.frac (30451036022028013839501) (5274355490485406245000) := rfl
  have hInt2 : (5274355490485406245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5274355490485406245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (27818825840013550286627689322685000025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (30451036022028013839501 : Int) * (30451036022028013839501 : Int) * (27818825840013550286627689322685000025000000 : Int) = (927265594814847685355519739785247587787929001 : Int) * 5274355490485406245000 * 5274355490485406245000 := rfl
  have hBridge6 : (q11EdgeS003G037082F03U * q11EdgeS003G037082F03U) = N3.frac (927265594814847685355519739785247587787929001) (27818825840013550286627689322685000025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G037082F03U ^ 2) = (q11EdgeS003G037082F03U * q11EdgeS003G037082F03U) := pow_two q11EdgeS003G037082F03U
  have hBridge8 : (q11EdgeS003G037082F03U ^ 2) = N3.frac (927265594814847685355519739785247587787929001) (27818825840013550286627689322685000025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((927265594814847685355519739785247587787929001 : Int) * 1112753033600542011465107572907400001 + (287749525530903777880900000000000000 : Int) * 27818825840013550286627689322685000025000000) * (27818825840013550286627689322685000025000000 : Int) = (934459332953120279802542239785247587787929001 : Int) * 27818825840013550286627689322685000025000000 * 1112753033600542011465107572907400001 := rfl
  have hBridge21 : ((q11EdgeS003G037082F03U ^ 2) + (q11EdgeS003G037082Y ^ 2)) = N3.frac (934459332953120279802542239785247587787929001) (27818825840013550286627689322685000025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G037082F03LogArgument = N3.frac (934459332953120279802542239785247587787929001) (27818825840013550286627689322685000025000000) := rfl
  have hInt23 : (27818825840013550286627689322685000025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (27818825840013550286627689322685000025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (934459332953120279802542239785247587787929001 : Int) * 27818825840013550286627689322685000025000000 = (934459332953120279802542239785247587787929001 : Int) * 27818825840013550286627689322685000025000000 := rfl
  have hBridge26 : ((q11EdgeS003G037082F03U ^ 2) + (q11EdgeS003G037082Y ^ 2)) = q11EdgeS003G037082F03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G037082F03AtanArgument_exact : q11EdgeS003G037082F03U / q11EdgeS003G037082Y = q11EdgeS003G037082F03AtanArgument := by
  have hBridge1 : q11EdgeS003G037082F03U = N3.frac (30451036022028013839501) (5274355490485406245000) := rfl
  have hBridge2 : q11EdgeS003G037082Y = N3.frac (536422898030000000) (1054871098097081249) := rfl
  have hInt3 : (5274355490485406245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1054871098097081249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2682114490150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (536422898030000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (30451036022028013839501 : Int) * 1054871098097081249 * (2682114490150000000000 : Int) = (30451036022028013839501 : Int) * 5274355490485406245000 * (536422898030000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G037082F03U / q11EdgeS003G037082Y) = N3.frac (30451036022028013839501) (2682114490150000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G037082F03AtanArgument = N3.frac (30451036022028013839501) (2682114490150000000000) := rfl
  have hInt10 : (2682114490150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2682114490150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (30451036022028013839501 : Int) * 2682114490150000000000 = (30451036022028013839501 : Int) * 2682114490150000000000 := rfl
  have hBridge13 : (q11EdgeS003G037082F03U / q11EdgeS003G037082Y) = q11EdgeS003G037082F03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G037082F03LogK : Int := 5
def q11EdgeS003G037082F03LogDown : Rat := ((1154174456551 : Rat) / 1099511627776)
def q11EdgeS003G037082F03LogUp : Rat := ((144271807069 : Rat) / 137438953472)
def q11EdgeS003G037082F03LogY : Rat := ((54662828775 : Rat) / 2253686084327)
theorem q11EdgeS003G037082F03LogK_exact : logRed q11EdgeS003G037082F03LogArgument = q11EdgeS003G037082F03LogK := by
  have hBridge1 : q11EdgeS003G037082F03LogArgument = N3.frac (934459332953120279802542239785247587787929001) (27818825840013550286627689322685000025000000) := rfl
  have hInt2 : (27818825840013550286627689322685000025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-8981609755707463784296691915528997296928999 : Int) * 934459332953120279802542239785247587787929001 + (301700334494043695149613680313065511924255182 : Int) * 27818825840013550286627689322685000025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G037082F03LogArgument.num = (934459332953120279802542239785247587787929001 : Int) ∧ q11EdgeS003G037082F03LogArgument.den = (27818825840013550286627689322685000025000000 : Nat) := N3.canonical hInt2 (-8981609755707463784296691915528997296928999) (301700334494043695149613680313065511924255182) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 149 ≤ 934459332953120279802542239785247587787929001 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (934459332953120279802542239785247587787929001 : Nat) < 2 ^ (149 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 934459332953120279802542239785247587787929001 = 149 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 27818825840013550286627689322685000025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (27818825840013550286627689322685000025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 27818825840013550286627689322685000025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt12 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt13 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge14 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (5 : Int) = (32 : Rat) := hBridge14
  have hBridge16 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge15.trans hBridge11
  have hInt17 : (27818825840013550286627689322685000025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (890202426880433609172086058325920000800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (934459332953120279802542239785247587787929001 : Int) * 1 * (890202426880433609172086058325920000800000000 : Int) = (934459332953120279802542239785247587787929001 : Int) * 27818825840013550286627689322685000025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS003G037082F03LogArgument / pow2z (5 : Int)) = N3.frac (934459332953120279802542239785247587787929001) (890202426880433609172086058325920000800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (890202426880433609172086058325920000800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 890202426880433609172086058325920000799999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (934459332953120279802542239785247587787929001 : Int) * 3 ≤ (4 : Int) * 890202426880433609172086058325920000800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 757431708662373597280717513947937239836212997 rfl
  have hBridge42 : (q11EdgeS003G037082F03LogArgument / pow2z (5 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (890202426880433609172086058325920000800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 890202426880433609172086058325920000799999999 rfl
  have hInt45 : (2 : Int) * 890202426880433609172086058325920000800000000 ≤ (934459332953120279802542239785247587787929001 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1022973145098493621063454602703902761763787003 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G037082F03LogArgument / pow2z (5 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (149 : Int) - 144 = 5 := rfl
  have he : (Nat.log2 q11EdgeS003G037082F03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G037082F03LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 934459332953120279802542239785247587787929001 : Int) - (Nat.log2 27818825840013550286627689322685000025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G037082F03LogArgument (5) he hBridge42 hBridge46
theorem q11EdgeS003G037082F03LogDown_exact : rdn (q11EdgeS003G037082F03LogArgument / pow2z q11EdgeS003G037082F03LogK) = q11EdgeS003G037082F03LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G037082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS003G037082F03LogK]
  have hBridge8 : pow2z q11EdgeS003G037082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G037082F03LogArgument = N3.frac (934459332953120279802542239785247587787929001) (27818825840013550286627689322685000025000000) := rfl
  have hInt10 : (27818825840013550286627689322685000025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (890202426880433609172086058325920000800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (934459332953120279802542239785247587787929001 : Int) * 1 * (890202426880433609172086058325920000800000000 : Int) = (934459332953120279802542239785247587787929001 : Int) * 27818825840013550286627689322685000025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS003G037082F03LogArgument / pow2z q11EdgeS003G037082F03LogK) = N3.frac (934459332953120279802542239785247587787929001) (890202426880433609172086058325920000800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (890202426880433609172086058325920000800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1154174456551 : Int) * 890202426880433609172086058325920000800000000 ≤ (934459332953120279802542239785247587787929001 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 654660822581838521952078159441789732627531776 rfl
  have hInt18 : (934459332953120279802542239785247587787929001 : Int) * 1099511627776 < ((1154174456551 : Int)+1) * 890202426880433609172086058325920000800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 235541604298595087220007898884130268172468223 rfl
  have hBridge19 : (rdn (q11EdgeS003G037082F03LogArgument / pow2z q11EdgeS003G037082F03LogK)) = N3.frac (1154174456551) 1099511627776 := root129_rdn_cert (1154174456551 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G037082F03LogDown = N3.frac (1154174456551) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1154174456551 : Int) * 1099511627776 = (1154174456551 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G037082F03LogArgument / pow2z q11EdgeS003G037082F03LogK)) = q11EdgeS003G037082F03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G037082F03LogUp_exact : rup (q11EdgeS003G037082F03LogArgument / pow2z q11EdgeS003G037082F03LogK) = q11EdgeS003G037082F03LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G037082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS003G037082F03LogK]
  have hBridge8 : pow2z q11EdgeS003G037082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G037082F03LogArgument = N3.frac (934459332953120279802542239785247587787929001) (27818825840013550286627689322685000025000000) := rfl
  have hInt10 : (27818825840013550286627689322685000025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (890202426880433609172086058325920000800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (934459332953120279802542239785247587787929001 : Int) * 1 * (890202426880433609172086058325920000800000000 : Int) = (934459332953120279802542239785247587787929001 : Int) * 27818825840013550286627689322685000025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS003G037082F03LogArgument / pow2z q11EdgeS003G037082F03LogK) = N3.frac (934459332953120279802542239785247587787929001) (890202426880433609172086058325920000800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (890202426880433609172086058325920000800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1154174456552 : Int)-1) * 890202426880433609172086058325920000800000000 < (934459332953120279802542239785247587787929001 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 654660822581838521952078159441789732627531775 rfl
  have hInt18 : (934459332953120279802542239785247587787929001 : Int) * 1099511627776 ≤ (1154174456552 : Int) * 890202426880433609172086058325920000800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 235541604298595087220007898884130268172468224 rfl
  have hBridge19 : (rup (q11EdgeS003G037082F03LogArgument / pow2z q11EdgeS003G037082F03LogK)) = N3.frac (1154174456552) 1099511627776 := root129_rup_cert (1154174456552 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G037082F03LogUp = N3.frac (144271807069) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1154174456552 : Int) * 137438953472 = (144271807069 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G037082F03LogArgument / pow2z q11EdgeS003G037082F03LogK)) = q11EdgeS003G037082F03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G037082F03LogY_exact : logCoordinate q11EdgeS003G037082F03LogDown = q11EdgeS003G037082F03LogY := by
  have hBridge1 : q11EdgeS003G037082F03LogDown = N3.frac (1154174456551) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1154174456551 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (54662828775 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS003G037082F03LogDown - (1 : Rat)) = N3.frac (54662828775) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1154174456551 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2253686084327 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS003G037082F03LogDown + (1 : Rat)) = N3.frac (2253686084327) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2253686084327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2253686084327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (54662828775 : Int) * 1099511627776 * (2253686084327 : Int) = (54662828775 : Int) * 1099511627776 * (2253686084327 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G037082F03LogDown - (1 : Rat)) / (q11EdgeS003G037082F03LogDown + (1 : Rat))) = N3.frac (54662828775) (2253686084327) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G037082F03LogDown = ((q11EdgeS003G037082F03LogDown - (1 : Rat)) / (q11EdgeS003G037082F03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G037082F03LogDown = N3.frac (54662828775) (2253686084327) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G037082F03LogY = N3.frac (54662828775) (2253686084327) := rfl
  have hInt23 : (2253686084327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2253686084327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (54662828775 : Int) * 2253686084327 = (54662828775 : Int) * 2253686084327 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G037082F03LogDown = q11EdgeS003G037082F03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G037082F03LogH0 : Rat := ((260321562724914190948937635853325126789242186497082256433798969084577027893334036381745735541960174691324134322791840179344348 : Rat) / 260270505830572927470807655797725870876737458722779692829304814356679354478882592634071737620955455501880432178796713098294973)
def q11EdgeS003G037082F03LogH1 : Rat := ((51261515793598387309727563536737935510044108567848697576605872850444369197523160828967051150185963437 : Rat) / 153730261046709255550014795010099735145607691082947404357399898742292579040913151633434027446804246311)
def q11EdgeS003G037082F03LogH2 : Rat := ((10093314483428719707892015632713217877969147008422317594708769621910156165728 : Rat) / 50445364922826424457267929491484213678561989167081447265725806703621003469265)
def q11EdgeS003G037082F03LogH3 : Rat := ((283899838643042350024600498799759622789732007396951 : Rat) / 1986389530496356990683160755247029318216386733226157)
def q11EdgeS003G037082F03LogH4 : Rat := ((55897002857227988017477844 : Rat) / 502830995702227409749249971)
def q11EdgeS003G037082F03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G037082F03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G037082F03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G037082F03LogP1 : Rat := ((2988024849684968000625 : Rat) / 5079100966689165755042929)
def q11EdgeS003G037082F03LogP2 : Rat := ((8928292502334875614743876223130210000390625 : Rat) / 25797266629822818060820269548662718418394632899041)
def q11EdgeS003G037082F03LogP3 : Rat := ((26677959862232593520498350819332516711775463529644571875244140625 : Rat) / 131026921877471232356540076601257697866394777057354408482404692736677931089)
def q11EdgeS003G037082F03LogP4 : Rat := ((79714407007249154884552923144129154842820880504185467549029267943420476562652587890625 : Rat) / 665498965570169937445951493550215303660639355337434650897835059490444065112178145599281504098719681)
def q11EdgeS003G037082F03LogP5 : Rat := ((238188629015562015918056804112738291598750916102023880195136540094458906847440167426148809814548492431640625 : Rat) / 3380136439358089967153346179191245076321265697698437569211750835801030577647825878364568021051369551972473145179178092185649)
def q11EdgeS003G037082F03LogP6 : Rat := ((711713542410893300252086654536473205679155299364636222964257366483395231586909138374567229478850379703625279235899448394775390625 : Rat) / 17168054256684949453461804513639026430444710032062276891465436633510999036761999946054128423134218629655411088733457128917426067066913329569432725921)
theorem q11EdgeS003G037082F03LogH6_exact : hsum (q11EdgeS003G037082F03LogY ^ 2) 6 0 = q11EdgeS003G037082F03LogH6 := by
  have hBridge1 : q11EdgeS003G037082F03LogY = N3.frac (54662828775) (2253686084327) := rfl
  have hInt2 : (2253686084327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2253686084327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5079100966689165755042929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (54662828775 : Int) * (54662828775 : Int) * (5079100966689165755042929 : Int) = (2988024849684968000625 : Int) * 2253686084327 * 2253686084327 := rfl
  have hBridge6 : (q11EdgeS003G037082F03LogY * q11EdgeS003G037082F03LogY) = N3.frac (2988024849684968000625) (5079100966689165755042929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G037082F03LogY ^ 2) = (q11EdgeS003G037082F03LogY * q11EdgeS003G037082F03LogY) := pow_two q11EdgeS003G037082F03LogY
  have hBridge8 : (q11EdgeS003G037082F03LogY ^ 2) = N3.frac (2988024849684968000625) (5079100966689165755042929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G037082F03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G037082F03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G037082F03LogH5_exact : hsum (q11EdgeS003G037082F03LogY ^ 2) 5 1 = q11EdgeS003G037082F03LogH5 := by
  have hBridge1 : q11EdgeS003G037082F03LogY = N3.frac (54662828775) (2253686084327) := rfl
  have hInt2 : (2253686084327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2253686084327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5079100966689165755042929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (54662828775 : Int) * (54662828775 : Int) * (5079100966689165755042929 : Int) = (2988024849684968000625 : Int) * 2253686084327 * 2253686084327 := rfl
  have hBridge6 : (q11EdgeS003G037082F03LogY * q11EdgeS003G037082F03LogY) = N3.frac (2988024849684968000625) (5079100966689165755042929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G037082F03LogY ^ 2) = (q11EdgeS003G037082F03LogY * q11EdgeS003G037082F03LogY) := pow_two q11EdgeS003G037082F03LogY
  have hBridge8 : (q11EdgeS003G037082F03LogY ^ 2) = N3.frac (2988024849684968000625) (5079100966689165755042929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G037082F03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G037082F03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5079100966689165755042929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2988024849684968000625 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5079100966689165755042929 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G037082F03LogY ^ 2) * q11EdgeS003G037082F03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G037082F03LogY ^ 2) * q11EdgeS003G037082F03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G037082F03LogY ^ 2) * q11EdgeS003G037082F03LogH6)) = q11EdgeS003G037082F03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G037082F03LogY ^ 2) 5 0 q11EdgeS003G037082F03LogH6 q11EdgeS003G037082F03LogH5 q11EdgeS003G037082F03LogH6_exact hBridge32
theorem q11EdgeS003G037082F03LogH4_exact : hsum (q11EdgeS003G037082F03LogY ^ 2) 4 2 = q11EdgeS003G037082F03LogH4 := by
  have hBridge1 : q11EdgeS003G037082F03LogY = N3.frac (54662828775) (2253686084327) := rfl
  have hInt2 : (2253686084327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2253686084327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5079100966689165755042929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (54662828775 : Int) * (54662828775 : Int) * (5079100966689165755042929 : Int) = (2988024849684968000625 : Int) * 2253686084327 * 2253686084327 := rfl
  have hBridge6 : (q11EdgeS003G037082F03LogY * q11EdgeS003G037082F03LogY) = N3.frac (2988024849684968000625) (5079100966689165755042929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G037082F03LogY ^ 2) = (q11EdgeS003G037082F03LogY * q11EdgeS003G037082F03LogY) := pow_two q11EdgeS003G037082F03LogY
  have hBridge8 : (q11EdgeS003G037082F03LogY ^ 2) = N3.frac (2988024849684968000625) (5079100966689165755042929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G037082F03LogH4 = N3.frac (55897002857227988017477844) (502830995702227409749249971) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G037082F03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5079100966689165755042929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (55870110633580823305472219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2988024849684968000625 : Int) * (1 : Int) * (55870110633580823305472219 : Int) = (2988024849684968000625 : Int) * 5079100966689165755042929 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G037082F03LogY ^ 2) * q11EdgeS003G037082F03LogH5) = N3.frac (2988024849684968000625) (55870110633580823305472219) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (55870110633580823305472219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (502830995702227409749249971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 55870110633580823305472219 + (2988024849684968000625 : Int) * 9) * (502830995702227409749249971 : Int) = (55897002857227988017477844 : Int) * 9 * 55870110633580823305472219 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G037082F03LogY ^ 2) * q11EdgeS003G037082F03LogH5)) = N3.frac (55897002857227988017477844) (502830995702227409749249971) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (502830995702227409749249971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (502830995702227409749249971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (55897002857227988017477844 : Int) * 502830995702227409749249971 = (55897002857227988017477844 : Int) * 502830995702227409749249971 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G037082F03LogY ^ 2) * q11EdgeS003G037082F03LogH5)) = q11EdgeS003G037082F03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G037082F03LogY ^ 2) 4 1 q11EdgeS003G037082F03LogH5 q11EdgeS003G037082F03LogH4 q11EdgeS003G037082F03LogH5_exact hBridge32
theorem q11EdgeS003G037082F03LogH3_exact : hsum (q11EdgeS003G037082F03LogY ^ 2) 3 3 = q11EdgeS003G037082F03LogH3 := by
  have hBridge1 : q11EdgeS003G037082F03LogY = N3.frac (54662828775) (2253686084327) := rfl
  have hInt2 : (2253686084327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2253686084327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5079100966689165755042929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (54662828775 : Int) * (54662828775 : Int) * (5079100966689165755042929 : Int) = (2988024849684968000625 : Int) * 2253686084327 * 2253686084327 := rfl
  have hBridge6 : (q11EdgeS003G037082F03LogY * q11EdgeS003G037082F03LogY) = N3.frac (2988024849684968000625) (5079100966689165755042929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G037082F03LogY ^ 2) = (q11EdgeS003G037082F03LogY * q11EdgeS003G037082F03LogY) := pow_two q11EdgeS003G037082F03LogY
  have hBridge8 : (q11EdgeS003G037082F03LogY ^ 2) = N3.frac (2988024849684968000625) (5079100966689165755042929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G037082F03LogH3 = N3.frac (283899838643042350024600498799759622789732007396951) (1986389530496356990683160755247029318216386733226157) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G037082F03LogH4 = N3.frac (55897002857227988017477844) (502830995702227409749249971) := rfl
  have hInt19 : (5079100966689165755042929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (502830995702227409749249971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (283769932928050998669022965035289902602340961889451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2988024849684968000625 : Int) * (55897002857227988017477844 : Int) * (283769932928050998669022965035289902602340961889451 : Int) = (18557959284478765082504823495674312484435072500 : Int) * 5079100966689165755042929 * 502830995702227409749249971 := rfl
  have hBridge23 : ((q11EdgeS003G037082F03LogY ^ 2) * q11EdgeS003G037082F03LogH4) = N3.frac (18557959284478765082504823495674312484435072500) (283769932928050998669022965035289902602340961889451) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (283769932928050998669022965035289902602340961889451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1986389530496356990683160755247029318216386733226157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 283769932928050998669022965035289902602340961889451 + (18557959284478765082504823495674312484435072500 : Int) * 7) * (1986389530496356990683160755247029318216386733226157 : Int) = (283899838643042350024600498799759622789732007396951 : Int) * 7 * 283769932928050998669022965035289902602340961889451 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G037082F03LogY ^ 2) * q11EdgeS003G037082F03LogH4)) = N3.frac (283899838643042350024600498799759622789732007396951) (1986389530496356990683160755247029318216386733226157) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1986389530496356990683160755247029318216386733226157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1986389530496356990683160755247029318216386733226157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (283899838643042350024600498799759622789732007396951 : Int) * 1986389530496356990683160755247029318216386733226157 = (283899838643042350024600498799759622789732007396951 : Int) * 1986389530496356990683160755247029318216386733226157 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G037082F03LogY ^ 2) * q11EdgeS003G037082F03LogH4)) = q11EdgeS003G037082F03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G037082F03LogY ^ 2) 3 2 q11EdgeS003G037082F03LogH4 q11EdgeS003G037082F03LogH3 q11EdgeS003G037082F03LogH4_exact hBridge32
theorem q11EdgeS003G037082F03LogH2_exact : hsum (q11EdgeS003G037082F03LogY ^ 2) 2 4 = q11EdgeS003G037082F03LogH2 := by
  have hBridge1 : q11EdgeS003G037082F03LogY = N3.frac (54662828775) (2253686084327) := rfl
  have hInt2 : (2253686084327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2253686084327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5079100966689165755042929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (54662828775 : Int) * (54662828775 : Int) * (5079100966689165755042929 : Int) = (2988024849684968000625 : Int) * 2253686084327 * 2253686084327 := rfl
  have hBridge6 : (q11EdgeS003G037082F03LogY * q11EdgeS003G037082F03LogY) = N3.frac (2988024849684968000625) (5079100966689165755042929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G037082F03LogY ^ 2) = (q11EdgeS003G037082F03LogY * q11EdgeS003G037082F03LogY) := pow_two q11EdgeS003G037082F03LogY
  have hBridge8 : (q11EdgeS003G037082F03LogY ^ 2) = N3.frac (2988024849684968000625) (5079100966689165755042929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G037082F03LogH2 = N3.frac (10093314483428719707892015632713217877969147008422317594708769621910156165728) (50445364922826424457267929491484213678561989167081447265725806703621003469265) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G037082F03LogH3 = N3.frac (283899838643042350024600498799759622789732007396951) (1986389530496356990683160755247029318216386733226157) := rfl
  have hInt19 : (5079100966689165755042929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1986389530496356990683160755247029318216386733226157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10089072984565284891453585898296842735712397833416289453145161340724200693853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2988024849684968000625 : Int) * (283899838643042350024600498799759622789732007396951 : Int) * (10089072984565284891453585898296842735712397833416289453145161340724200693853 : Int) = (848299772686963287685946883275028451349835001205628312721656237191094375 : Int) * 5079100966689165755042929 * 1986389530496356990683160755247029318216386733226157 := rfl
  have hBridge23 : ((q11EdgeS003G037082F03LogY ^ 2) * q11EdgeS003G037082F03LogH3) = N3.frac (848299772686963287685946883275028451349835001205628312721656237191094375) (10089072984565284891453585898296842735712397833416289453145161340724200693853) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10089072984565284891453585898296842735712397833416289453145161340724200693853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (50445364922826424457267929491484213678561989167081447265725806703621003469265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10089072984565284891453585898296842735712397833416289453145161340724200693853 + (848299772686963287685946883275028451349835001205628312721656237191094375 : Int) * 5) * (50445364922826424457267929491484213678561989167081447265725806703621003469265 : Int) = (10093314483428719707892015632713217877969147008422317594708769621910156165728 : Int) * 5 * 10089072984565284891453585898296842735712397833416289453145161340724200693853 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G037082F03LogY ^ 2) * q11EdgeS003G037082F03LogH3)) = N3.frac (10093314483428719707892015632713217877969147008422317594708769621910156165728) (50445364922826424457267929491484213678561989167081447265725806703621003469265) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (50445364922826424457267929491484213678561989167081447265725806703621003469265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (50445364922826424457267929491484213678561989167081447265725806703621003469265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (10093314483428719707892015632713217877969147008422317594708769621910156165728 : Int) * 50445364922826424457267929491484213678561989167081447265725806703621003469265 = (10093314483428719707892015632713217877969147008422317594708769621910156165728 : Int) * 50445364922826424457267929491484213678561989167081447265725806703621003469265 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G037082F03LogY ^ 2) * q11EdgeS003G037082F03LogH3)) = q11EdgeS003G037082F03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G037082F03LogY ^ 2) 2 3 q11EdgeS003G037082F03LogH3 q11EdgeS003G037082F03LogH2 q11EdgeS003G037082F03LogH3_exact hBridge32
theorem q11EdgeS003G037082F03LogH1_exact : hsum (q11EdgeS003G037082F03LogY ^ 2) 1 5 = q11EdgeS003G037082F03LogH1 := by
  have hBridge1 : q11EdgeS003G037082F03LogY = N3.frac (54662828775) (2253686084327) := rfl
  have hInt2 : (2253686084327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2253686084327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5079100966689165755042929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (54662828775 : Int) * (54662828775 : Int) * (5079100966689165755042929 : Int) = (2988024849684968000625 : Int) * 2253686084327 * 2253686084327 := rfl
  have hBridge6 : (q11EdgeS003G037082F03LogY * q11EdgeS003G037082F03LogY) = N3.frac (2988024849684968000625) (5079100966689165755042929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G037082F03LogY ^ 2) = (q11EdgeS003G037082F03LogY * q11EdgeS003G037082F03LogY) := pow_two q11EdgeS003G037082F03LogY
  have hBridge8 : (q11EdgeS003G037082F03LogY ^ 2) = N3.frac (2988024849684968000625) (5079100966689165755042929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G037082F03LogH1 = N3.frac (51261515793598387309727563536737935510044108567848697576605872850444369197523160828967051150185963437) (153730261046709255550014795010099735145607691082947404357399898742292579040913151633434027446804246311) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G037082F03LogH2 = N3.frac (10093314483428719707892015632713217877969147008422317594708769621910156165728) (50445364922826424457267929491484213678561989167081447265725806703621003469265) := rfl
  have hInt19 : (5079100966689165755042929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (50445364922826424457267929491484213678561989167081447265725806703621003469265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (51243420348903085183338265003366578381869230360982468119133299580764193013637717211144675815601415437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2988024849684968000625 : Int) * (10093314483428719707892015632713217877969147008422317594708769621910156165728 : Int) * (51243420348903085183338265003366578381869230360982468119133299580764193013637717211144675815601415437 : Int) = (6031814898434042129766177790452376058292735622076485824191089893392061295147872607458444861516000 : Int) * 5079100966689165755042929 * 50445364922826424457267929491484213678561989167081447265725806703621003469265 := rfl
  have hBridge23 : ((q11EdgeS003G037082F03LogY ^ 2) * q11EdgeS003G037082F03LogH2) = N3.frac (6031814898434042129766177790452376058292735622076485824191089893392061295147872607458444861516000) (51243420348903085183338265003366578381869230360982468119133299580764193013637717211144675815601415437) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (51243420348903085183338265003366578381869230360982468119133299580764193013637717211144675815601415437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (153730261046709255550014795010099735145607691082947404357399898742292579040913151633434027446804246311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 51243420348903085183338265003366578381869230360982468119133299580764193013637717211144675815601415437 + (6031814898434042129766177790452376058292735622076485824191089893392061295147872607458444861516000 : Int) * 3) * (153730261046709255550014795010099735145607691082947404357399898742292579040913151633434027446804246311 : Int) = (51261515793598387309727563536737935510044108567848697576605872850444369197523160828967051150185963437 : Int) * 3 * 51243420348903085183338265003366578381869230360982468119133299580764193013637717211144675815601415437 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G037082F03LogY ^ 2) * q11EdgeS003G037082F03LogH2)) = N3.frac (51261515793598387309727563536737935510044108567848697576605872850444369197523160828967051150185963437) (153730261046709255550014795010099735145607691082947404357399898742292579040913151633434027446804246311) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (153730261046709255550014795010099735145607691082947404357399898742292579040913151633434027446804246311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (153730261046709255550014795010099735145607691082947404357399898742292579040913151633434027446804246311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (51261515793598387309727563536737935510044108567848697576605872850444369197523160828967051150185963437 : Int) * 153730261046709255550014795010099735145607691082947404357399898742292579040913151633434027446804246311 = (51261515793598387309727563536737935510044108567848697576605872850444369197523160828967051150185963437 : Int) * 153730261046709255550014795010099735145607691082947404357399898742292579040913151633434027446804246311 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G037082F03LogY ^ 2) * q11EdgeS003G037082F03LogH2)) = q11EdgeS003G037082F03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G037082F03LogY ^ 2) 1 4 q11EdgeS003G037082F03LogH2 q11EdgeS003G037082F03LogH1 q11EdgeS003G037082F03LogH2_exact hBridge32
theorem q11EdgeS003G037082F03LogH0_exact : hsum (q11EdgeS003G037082F03LogY ^ 2) 0 6 = q11EdgeS003G037082F03LogH0 := by
  have hBridge1 : q11EdgeS003G037082F03LogY = N3.frac (54662828775) (2253686084327) := rfl
  have hInt2 : (2253686084327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2253686084327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5079100966689165755042929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (54662828775 : Int) * (54662828775 : Int) * (5079100966689165755042929 : Int) = (2988024849684968000625 : Int) * 2253686084327 * 2253686084327 := rfl
  have hBridge6 : (q11EdgeS003G037082F03LogY * q11EdgeS003G037082F03LogY) = N3.frac (2988024849684968000625) (5079100966689165755042929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G037082F03LogY ^ 2) = (q11EdgeS003G037082F03LogY * q11EdgeS003G037082F03LogY) := pow_two q11EdgeS003G037082F03LogY
  have hBridge8 : (q11EdgeS003G037082F03LogY ^ 2) = N3.frac (2988024849684968000625) (5079100966689165755042929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G037082F03LogH0 = N3.frac (260321562724914190948937635853325126789242186497082256433798969084577027893334036381745735541960174691324134322791840179344348) (260270505830572927470807655797725870876737458722779692829304814356679354478882592634071737620955455501880432178796713098294973) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G037082F03LogH1 = N3.frac (51261515793598387309727563536737935510044108567848697576605872850444369197523160828967051150185963437) (153730261046709255550014795010099735145607691082947404357399898742292579040913151633434027446804246311) := rfl
  have hInt19 : (5079100966689165755042929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (153730261046709255550014795010099735145607691082947404357399898742292579040913151633434027446804246311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (260270505830572927470807655797725870876737458722779692829304814356679354478882592634071737620955455501880432178796713098294973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2988024849684968000625 : Int) * (51261515793598387309727563536737935510044108567848697576605872850444369197523160828967051150185963437 : Int) * (260270505830572927470807655797725870876737458722779692829304814356679354478882592634071737620955455501880432178796713098294973 : Int) = (51056894341263478129980055599255912504727774302563604494154727897673414451443747673997921004719189443702143995127081049375 : Int) * 5079100966689165755042929 * 153730261046709255550014795010099735145607691082947404357399898742292579040913151633434027446804246311 := rfl
  have hBridge23 : ((q11EdgeS003G037082F03LogY ^ 2) * q11EdgeS003G037082F03LogH1) = N3.frac (51056894341263478129980055599255912504727774302563604494154727897673414451443747673997921004719189443702143995127081049375) (260270505830572927470807655797725870876737458722779692829304814356679354478882592634071737620955455501880432178796713098294973) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (260270505830572927470807655797725870876737458722779692829304814356679354478882592634071737620955455501880432178796713098294973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (260270505830572927470807655797725870876737458722779692829304814356679354478882592634071737620955455501880432178796713098294973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 260270505830572927470807655797725870876737458722779692829304814356679354478882592634071737620955455501880432178796713098294973 + (51056894341263478129980055599255912504727774302563604494154727897673414451443747673997921004719189443702143995127081049375 : Int) * 1) * (260270505830572927470807655797725870876737458722779692829304814356679354478882592634071737620955455501880432178796713098294973 : Int) = (260321562724914190948937635853325126789242186497082256433798969084577027893334036381745735541960174691324134322791840179344348 : Int) * 1 * 260270505830572927470807655797725870876737458722779692829304814356679354478882592634071737620955455501880432178796713098294973 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G037082F03LogY ^ 2) * q11EdgeS003G037082F03LogH1)) = N3.frac (260321562724914190948937635853325126789242186497082256433798969084577027893334036381745735541960174691324134322791840179344348) (260270505830572927470807655797725870876737458722779692829304814356679354478882592634071737620955455501880432178796713098294973) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (260270505830572927470807655797725870876737458722779692829304814356679354478882592634071737620955455501880432178796713098294973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (260270505830572927470807655797725870876737458722779692829304814356679354478882592634071737620955455501880432178796713098294973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (260321562724914190948937635853325126789242186497082256433798969084577027893334036381745735541960174691324134322791840179344348 : Int) * 260270505830572927470807655797725870876737458722779692829304814356679354478882592634071737620955455501880432178796713098294973 = (260321562724914190948937635853325126789242186497082256433798969084577027893334036381745735541960174691324134322791840179344348 : Int) * 260270505830572927470807655797725870876737458722779692829304814356679354478882592634071737620955455501880432178796713098294973 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G037082F03LogY ^ 2) * q11EdgeS003G037082F03LogH1)) = q11EdgeS003G037082F03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G037082F03LogY ^ 2) 0 5 q11EdgeS003G037082F03LogH1 q11EdgeS003G037082F03LogH0 q11EdgeS003G037082F03LogH1_exact hBridge32
theorem q11EdgeS003G037082F03LogP0_exact : (q11EdgeS003G037082F03LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G037082F03LogP0 := by
  have hBridge1 : q11EdgeS003G037082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G037082F03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G037082F03LogP1_exact : (q11EdgeS003G037082F03LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G037082F03LogP1 := by
  have hBridge1 : q11EdgeS003G037082F03LogP1 = N3.frac (2988024849684968000625) (5079100966689165755042929) := rfl
  have hBridge2 : q11EdgeS003G037082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G037082F03LogY = N3.frac (54662828775) (2253686084327) := rfl
  have hInt4 : (2253686084327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2253686084327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5079100966689165755042929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (54662828775 : Int) * (54662828775 : Int) * (5079100966689165755042929 : Int) = (2988024849684968000625 : Int) * 2253686084327 * 2253686084327 := rfl
  have hBridge8 : (q11EdgeS003G037082F03LogY * q11EdgeS003G037082F03LogY) = N3.frac (2988024849684968000625) (5079100966689165755042929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G037082F03LogY ^ 2) = (q11EdgeS003G037082F03LogY * q11EdgeS003G037082F03LogY) := pow_two q11EdgeS003G037082F03LogY
  have hBridge10 : (q11EdgeS003G037082F03LogY ^ 2) = N3.frac (2988024849684968000625) (5079100966689165755042929) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5079100966689165755042929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5079100966689165755042929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (2988024849684968000625 : Int) * (5079100966689165755042929 : Int) = (2988024849684968000625 : Int) * 1 * 5079100966689165755042929 := rfl
  have hBridge15 : (q11EdgeS003G037082F03LogP0 * (q11EdgeS003G037082F03LogY ^ 2)) = N3.frac (2988024849684968000625) (5079100966689165755042929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5079100966689165755042929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5079100966689165755042929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2988024849684968000625 : Int) * 5079100966689165755042929 = (2988024849684968000625 : Int) * 5079100966689165755042929 := rfl
  have hBridge19 : (q11EdgeS003G037082F03LogP0 * (q11EdgeS003G037082F03LogY ^ 2)) = q11EdgeS003G037082F03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G037082F03LogY ^ 2) 0 q11EdgeS003G037082F03LogP0 q11EdgeS003G037082F03LogP1 q11EdgeS003G037082F03LogP0_exact hBridge19
theorem q11EdgeS003G037082F03LogP2_exact : (q11EdgeS003G037082F03LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G037082F03LogP2 := by
  have hBridge1 : q11EdgeS003G037082F03LogP2 = N3.frac (8928292502334875614743876223130210000390625) (25797266629822818060820269548662718418394632899041) := rfl
  have hBridge2 : q11EdgeS003G037082F03LogP1 = N3.frac (2988024849684968000625) (5079100966689165755042929) := rfl
  have hBridge3 : q11EdgeS003G037082F03LogY = N3.frac (54662828775) (2253686084327) := rfl
  have hInt4 : (2253686084327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2253686084327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5079100966689165755042929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (54662828775 : Int) * (54662828775 : Int) * (5079100966689165755042929 : Int) = (2988024849684968000625 : Int) * 2253686084327 * 2253686084327 := rfl
  have hBridge8 : (q11EdgeS003G037082F03LogY * q11EdgeS003G037082F03LogY) = N3.frac (2988024849684968000625) (5079100966689165755042929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G037082F03LogY ^ 2) = (q11EdgeS003G037082F03LogY * q11EdgeS003G037082F03LogY) := pow_two q11EdgeS003G037082F03LogY
  have hBridge10 : (q11EdgeS003G037082F03LogY ^ 2) = N3.frac (2988024849684968000625) (5079100966689165755042929) := hBridge9.trans hBridge8
  have hInt11 : (5079100966689165755042929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5079100966689165755042929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (25797266629822818060820269548662718418394632899041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2988024849684968000625 : Int) * (2988024849684968000625 : Int) * (25797266629822818060820269548662718418394632899041 : Int) = (8928292502334875614743876223130210000390625 : Int) * 5079100966689165755042929 * 5079100966689165755042929 := rfl
  have hBridge15 : (q11EdgeS003G037082F03LogP1 * (q11EdgeS003G037082F03LogY ^ 2)) = N3.frac (8928292502334875614743876223130210000390625) (25797266629822818060820269548662718418394632899041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (25797266629822818060820269548662718418394632899041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (25797266629822818060820269548662718418394632899041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8928292502334875614743876223130210000390625 : Int) * 25797266629822818060820269548662718418394632899041 = (8928292502334875614743876223130210000390625 : Int) * 25797266629822818060820269548662718418394632899041 := rfl
  have hBridge19 : (q11EdgeS003G037082F03LogP1 * (q11EdgeS003G037082F03LogY ^ 2)) = q11EdgeS003G037082F03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G037082F03LogY ^ 2) 1 q11EdgeS003G037082F03LogP1 q11EdgeS003G037082F03LogP2 q11EdgeS003G037082F03LogP1_exact hBridge19
theorem q11EdgeS003G037082F03LogP3_exact : (q11EdgeS003G037082F03LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G037082F03LogP3 := by
  have hBridge1 : q11EdgeS003G037082F03LogP3 = N3.frac (26677959862232593520498350819332516711775463529644571875244140625) (131026921877471232356540076601257697866394777057354408482404692736677931089) := rfl
  have hBridge2 : q11EdgeS003G037082F03LogP2 = N3.frac (8928292502334875614743876223130210000390625) (25797266629822818060820269548662718418394632899041) := rfl
  have hBridge3 : q11EdgeS003G037082F03LogY = N3.frac (54662828775) (2253686084327) := rfl
  have hInt4 : (2253686084327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2253686084327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5079100966689165755042929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (54662828775 : Int) * (54662828775 : Int) * (5079100966689165755042929 : Int) = (2988024849684968000625 : Int) * 2253686084327 * 2253686084327 := rfl
  have hBridge8 : (q11EdgeS003G037082F03LogY * q11EdgeS003G037082F03LogY) = N3.frac (2988024849684968000625) (5079100966689165755042929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G037082F03LogY ^ 2) = (q11EdgeS003G037082F03LogY * q11EdgeS003G037082F03LogY) := pow_two q11EdgeS003G037082F03LogY
  have hBridge10 : (q11EdgeS003G037082F03LogY ^ 2) = N3.frac (2988024849684968000625) (5079100966689165755042929) := hBridge9.trans hBridge8
  have hInt11 : (25797266629822818060820269548662718418394632899041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5079100966689165755042929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (131026921877471232356540076601257697866394777057354408482404692736677931089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8928292502334875614743876223130210000390625 : Int) * (2988024849684968000625 : Int) * (131026921877471232356540076601257697866394777057354408482404692736677931089 : Int) = (26677959862232593520498350819332516711775463529644571875244140625 : Int) * 25797266629822818060820269548662718418394632899041 * 5079100966689165755042929 := rfl
  have hBridge15 : (q11EdgeS003G037082F03LogP2 * (q11EdgeS003G037082F03LogY ^ 2)) = N3.frac (26677959862232593520498350819332516711775463529644571875244140625) (131026921877471232356540076601257697866394777057354408482404692736677931089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (131026921877471232356540076601257697866394777057354408482404692736677931089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (131026921877471232356540076601257697866394777057354408482404692736677931089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (26677959862232593520498350819332516711775463529644571875244140625 : Int) * 131026921877471232356540076601257697866394777057354408482404692736677931089 = (26677959862232593520498350819332516711775463529644571875244140625 : Int) * 131026921877471232356540076601257697866394777057354408482404692736677931089 := rfl
  have hBridge19 : (q11EdgeS003G037082F03LogP2 * (q11EdgeS003G037082F03LogY ^ 2)) = q11EdgeS003G037082F03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G037082F03LogY ^ 2) 2 q11EdgeS003G037082F03LogP2 q11EdgeS003G037082F03LogP3 q11EdgeS003G037082F03LogP2_exact hBridge19
theorem q11EdgeS003G037082F03LogP4_exact : (q11EdgeS003G037082F03LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G037082F03LogP4 := by
  have hBridge1 : q11EdgeS003G037082F03LogP4 = N3.frac (79714407007249154884552923144129154842820880504185467549029267943420476562652587890625) (665498965570169937445951493550215303660639355337434650897835059490444065112178145599281504098719681) := rfl
  have hBridge2 : q11EdgeS003G037082F03LogP3 = N3.frac (26677959862232593520498350819332516711775463529644571875244140625) (131026921877471232356540076601257697866394777057354408482404692736677931089) := rfl
  have hBridge3 : q11EdgeS003G037082F03LogY = N3.frac (54662828775) (2253686084327) := rfl
  have hInt4 : (2253686084327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2253686084327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5079100966689165755042929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (54662828775 : Int) * (54662828775 : Int) * (5079100966689165755042929 : Int) = (2988024849684968000625 : Int) * 2253686084327 * 2253686084327 := rfl
  have hBridge8 : (q11EdgeS003G037082F03LogY * q11EdgeS003G037082F03LogY) = N3.frac (2988024849684968000625) (5079100966689165755042929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G037082F03LogY ^ 2) = (q11EdgeS003G037082F03LogY * q11EdgeS003G037082F03LogY) := pow_two q11EdgeS003G037082F03LogY
  have hBridge10 : (q11EdgeS003G037082F03LogY ^ 2) = N3.frac (2988024849684968000625) (5079100966689165755042929) := hBridge9.trans hBridge8
  have hInt11 : (131026921877471232356540076601257697866394777057354408482404692736677931089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5079100966689165755042929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (665498965570169937445951493550215303660639355337434650897835059490444065112178145599281504098719681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (26677959862232593520498350819332516711775463529644571875244140625 : Int) * (2988024849684968000625 : Int) * (665498965570169937445951493550215303660639355337434650897835059490444065112178145599281504098719681 : Int) = (79714407007249154884552923144129154842820880504185467549029267943420476562652587890625 : Int) * 131026921877471232356540076601257697866394777057354408482404692736677931089 * 5079100966689165755042929 := rfl
  have hBridge15 : (q11EdgeS003G037082F03LogP3 * (q11EdgeS003G037082F03LogY ^ 2)) = N3.frac (79714407007249154884552923144129154842820880504185467549029267943420476562652587890625) (665498965570169937445951493550215303660639355337434650897835059490444065112178145599281504098719681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (665498965570169937445951493550215303660639355337434650897835059490444065112178145599281504098719681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (665498965570169937445951493550215303660639355337434650897835059490444065112178145599281504098719681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (79714407007249154884552923144129154842820880504185467549029267943420476562652587890625 : Int) * 665498965570169937445951493550215303660639355337434650897835059490444065112178145599281504098719681 = (79714407007249154884552923144129154842820880504185467549029267943420476562652587890625 : Int) * 665498965570169937445951493550215303660639355337434650897835059490444065112178145599281504098719681 := rfl
  have hBridge19 : (q11EdgeS003G037082F03LogP3 * (q11EdgeS003G037082F03LogY ^ 2)) = q11EdgeS003G037082F03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G037082F03LogY ^ 2) 3 q11EdgeS003G037082F03LogP3 q11EdgeS003G037082F03LogP4 q11EdgeS003G037082F03LogP3_exact hBridge19
theorem q11EdgeS003G037082F03LogP5_exact : (q11EdgeS003G037082F03LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G037082F03LogP5 := by
  have hBridge1 : q11EdgeS003G037082F03LogP5 = N3.frac (238188629015562015918056804112738291598750916102023880195136540094458906847440167426148809814548492431640625) (3380136439358089967153346179191245076321265697698437569211750835801030577647825878364568021051369551972473145179178092185649) := rfl
  have hBridge2 : q11EdgeS003G037082F03LogP4 = N3.frac (79714407007249154884552923144129154842820880504185467549029267943420476562652587890625) (665498965570169937445951493550215303660639355337434650897835059490444065112178145599281504098719681) := rfl
  have hBridge3 : q11EdgeS003G037082F03LogY = N3.frac (54662828775) (2253686084327) := rfl
  have hInt4 : (2253686084327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2253686084327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5079100966689165755042929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (54662828775 : Int) * (54662828775 : Int) * (5079100966689165755042929 : Int) = (2988024849684968000625 : Int) * 2253686084327 * 2253686084327 := rfl
  have hBridge8 : (q11EdgeS003G037082F03LogY * q11EdgeS003G037082F03LogY) = N3.frac (2988024849684968000625) (5079100966689165755042929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G037082F03LogY ^ 2) = (q11EdgeS003G037082F03LogY * q11EdgeS003G037082F03LogY) := pow_two q11EdgeS003G037082F03LogY
  have hBridge10 : (q11EdgeS003G037082F03LogY ^ 2) = N3.frac (2988024849684968000625) (5079100966689165755042929) := hBridge9.trans hBridge8
  have hInt11 : (665498965570169937445951493550215303660639355337434650897835059490444065112178145599281504098719681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5079100966689165755042929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3380136439358089967153346179191245076321265697698437569211750835801030577647825878364568021051369551972473145179178092185649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (79714407007249154884552923144129154842820880504185467549029267943420476562652587890625 : Int) * (2988024849684968000625 : Int) * (3380136439358089967153346179191245076321265697698437569211750835801030577647825878364568021051369551972473145179178092185649 : Int) = (238188629015562015918056804112738291598750916102023880195136540094458906847440167426148809814548492431640625 : Int) * 665498965570169937445951493550215303660639355337434650897835059490444065112178145599281504098719681 * 5079100966689165755042929 := rfl
  have hBridge15 : (q11EdgeS003G037082F03LogP4 * (q11EdgeS003G037082F03LogY ^ 2)) = N3.frac (238188629015562015918056804112738291598750916102023880195136540094458906847440167426148809814548492431640625) (3380136439358089967153346179191245076321265697698437569211750835801030577647825878364568021051369551972473145179178092185649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3380136439358089967153346179191245076321265697698437569211750835801030577647825878364568021051369551972473145179178092185649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3380136439358089967153346179191245076321265697698437569211750835801030577647825878364568021051369551972473145179178092185649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (238188629015562015918056804112738291598750916102023880195136540094458906847440167426148809814548492431640625 : Int) * 3380136439358089967153346179191245076321265697698437569211750835801030577647825878364568021051369551972473145179178092185649 = (238188629015562015918056804112738291598750916102023880195136540094458906847440167426148809814548492431640625 : Int) * 3380136439358089967153346179191245076321265697698437569211750835801030577647825878364568021051369551972473145179178092185649 := rfl
  have hBridge19 : (q11EdgeS003G037082F03LogP4 * (q11EdgeS003G037082F03LogY ^ 2)) = q11EdgeS003G037082F03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G037082F03LogY ^ 2) 4 q11EdgeS003G037082F03LogP4 q11EdgeS003G037082F03LogP5 q11EdgeS003G037082F03LogP4_exact hBridge19
theorem q11EdgeS003G037082F03LogP6_exact : (q11EdgeS003G037082F03LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G037082F03LogP6 := by
  have hBridge1 : q11EdgeS003G037082F03LogP6 = N3.frac (711713542410893300252086654536473205679155299364636222964257366483395231586909138374567229478850379703625279235899448394775390625) (17168054256684949453461804513639026430444710032062276891465436633510999036761999946054128423134218629655411088733457128917426067066913329569432725921) := rfl
  have hBridge2 : q11EdgeS003G037082F03LogP5 = N3.frac (238188629015562015918056804112738291598750916102023880195136540094458906847440167426148809814548492431640625) (3380136439358089967153346179191245076321265697698437569211750835801030577647825878364568021051369551972473145179178092185649) := rfl
  have hBridge3 : q11EdgeS003G037082F03LogY = N3.frac (54662828775) (2253686084327) := rfl
  have hInt4 : (2253686084327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2253686084327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5079100966689165755042929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (54662828775 : Int) * (54662828775 : Int) * (5079100966689165755042929 : Int) = (2988024849684968000625 : Int) * 2253686084327 * 2253686084327 := rfl
  have hBridge8 : (q11EdgeS003G037082F03LogY * q11EdgeS003G037082F03LogY) = N3.frac (2988024849684968000625) (5079100966689165755042929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G037082F03LogY ^ 2) = (q11EdgeS003G037082F03LogY * q11EdgeS003G037082F03LogY) := pow_two q11EdgeS003G037082F03LogY
  have hBridge10 : (q11EdgeS003G037082F03LogY ^ 2) = N3.frac (2988024849684968000625) (5079100966689165755042929) := hBridge9.trans hBridge8
  have hInt11 : (3380136439358089967153346179191245076321265697698437569211750835801030577647825878364568021051369551972473145179178092185649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5079100966689165755042929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (17168054256684949453461804513639026430444710032062276891465436633510999036761999946054128423134218629655411088733457128917426067066913329569432725921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (238188629015562015918056804112738291598750916102023880195136540094458906847440167426148809814548492431640625 : Int) * (2988024849684968000625 : Int) * (17168054256684949453461804513639026430444710032062276891465436633510999036761999946054128423134218629655411088733457128917426067066913329569432725921 : Int) = (711713542410893300252086654536473205679155299364636222964257366483395231586909138374567229478850379703625279235899448394775390625 : Int) * 3380136439358089967153346179191245076321265697698437569211750835801030577647825878364568021051369551972473145179178092185649 * 5079100966689165755042929 := rfl
  have hBridge15 : (q11EdgeS003G037082F03LogP5 * (q11EdgeS003G037082F03LogY ^ 2)) = N3.frac (711713542410893300252086654536473205679155299364636222964257366483395231586909138374567229478850379703625279235899448394775390625) (17168054256684949453461804513639026430444710032062276891465436633510999036761999946054128423134218629655411088733457128917426067066913329569432725921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (17168054256684949453461804513639026430444710032062276891465436633510999036761999946054128423134218629655411088733457128917426067066913329569432725921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (17168054256684949453461804513639026430444710032062276891465436633510999036761999946054128423134218629655411088733457128917426067066913329569432725921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (711713542410893300252086654536473205679155299364636222964257366483395231586909138374567229478850379703625279235899448394775390625 : Int) * 17168054256684949453461804513639026430444710032062276891465436633510999036761999946054128423134218629655411088733457128917426067066913329569432725921 = (711713542410893300252086654536473205679155299364636222964257366483395231586909138374567229478850379703625279235899448394775390625 : Int) * 17168054256684949453461804513639026430444710032062276891465436633510999036761999946054128423134218629655411088733457128917426067066913329569432725921 := rfl
  have hBridge19 : (q11EdgeS003G037082F03LogP5 * (q11EdgeS003G037082F03LogY ^ 2)) = q11EdgeS003G037082F03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G037082F03LogY ^ 2) 5 q11EdgeS003G037082F03LogP5 q11EdgeS003G037082F03LogP6 q11EdgeS003G037082F03LogP5_exact hBridge19
def q11EdgeS003G037082F03LogPositive : QI := ⟨((3863964376769 : Rat) / 1099511627776), ((3863964376771 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G037082F03LogPositive_exact : logPos q11EdgeS003G037082F03LogArgument q11EdgeS003G037082F03LogK = q11EdgeS003G037082F03LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G037082F03LogArgument q11EdgeS003G037082F03LogK q11EdgeS003G037082F03LogDown q11EdgeS003G037082F03LogUp q11EdgeS003G037082F03LogY q11EdgeS003G037082F03LogH0 q11EdgeS003G037082F03LogP6 q11EdgeS003G037082F03LogPositive
    q11EdgeS003G037082F03LogDown_exact q11EdgeS003G037082F03LogUp_exact q11EdgeS003G037082F03LogY_exact q11EdgeS003G037082F03LogH0_exact q11EdgeS003G037082F03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G037082F03LogDown = N3.frac (1154174456551) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G037082F03LogUp = N3.frac (144271807069) (137438953472) := rfl
  have hBridge6 : q11EdgeS003G037082F03LogY = N3.frac (54662828775) (2253686084327) := rfl
  have hBridge7 : q11EdgeS003G037082F03LogH0 = N3.frac (260321562724914190948937635853325126789242186497082256433798969084577027893334036381745735541960174691324134322791840179344348) (260270505830572927470807655797725870876737458722779692829304814356679354478882592634071737620955455501880432178796713098294973) := rfl
  have hBridge8 : q11EdgeS003G037082F03LogP6 = N3.frac (711713542410893300252086654536473205679155299364636222964257366483395231586909138374567229478850379703625279235899448394775390625) (17168054256684949453461804513639026430444710032062276891465436633510999036761999946054128423134218629655411088733457128917426067066913329569432725921) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1154174456551 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1154174456550 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G037082F03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2253686084327 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2253686084326 rfl
  have hInt15 : (0 : Int) * 2253686084327 ≤ (54662828775 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 54662828775 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS003G037082F03LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2253686084327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (260270505830572927470807655797725870876737458722779692829304814356679354478882592634071737620955455501880432178796713098294973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (586568017151111523794697877394950817487540449821746156529547807065034347933794919803842987125388035050521599782374853497034429960398188171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (54662828775 : Int) * (260321562724914190948937635853325126789242186497082256433798969084577027893334036381745735541960174691324134322791840179344348 : Int) * (586568017151111523794697877394950817487540449821746156529547807065034347933794919803842987125388035050521599782374853497034429960398188171 : Int) = (14229913009672406846409432756803612420085511152496624420531395169841752569031717394614987677516600857020939632511870939690665386488013700 : Int) * 2253686084327 * 260270505830572927470807655797725870876737458722779692829304814356679354478882592634071737620955455501880432178796713098294973 := rfl
  have hBridge21 : (q11EdgeS003G037082F03LogY * q11EdgeS003G037082F03LogH0) = N3.frac (14229913009672406846409432756803612420085511152496624420531395169841752569031717394614987677516600857020939632511870939690665386488013700) (586568017151111523794697877394950817487540449821746156529547807065034347933794919803842987125388035050521599782374853497034429960398188171) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (586568017151111523794697877394950817487540449821746156529547807065034347933794919803842987125388035050521599782374853497034429960398188171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (586568017151111523794697877394950817487540449821746156529547807065034347933794919803842987125388035050521599782374853497034429960398188171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (14229913009672406846409432756803612420085511152496624420531395169841752569031717394614987677516600857020939632511870939690665386488013700 : Int) * (586568017151111523794697877394950817487540449821746156529547807065034347933794919803842987125388035050521599782374853497034429960398188171 : Int) = (28459826019344813692818865513607224840171022304993248841062790339683505138063434789229975355033201714041879265023741879381330772976027400 : Int) * 1 * 586568017151111523794697877394950817487540449821746156529547807065034347933794919803842987125388035050521599782374853497034429960398188171 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS003G037082F03LogY * q11EdgeS003G037082F03LogH0)) = N3.frac (28459826019344813692818865513607224840171022304993248841062790339683505138063434789229975355033201714041879265023741879381330772976027400) (586568017151111523794697877394950817487540449821746156529547807065034347933794919803842987125388035050521599782374853497034429960398188171) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2253686084327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (17168054256684949453461804513639026430444710032062276891465436633510999036761999946054128423134218629655411088733457128917426067066913329569432725921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (38691404973261788297446252929198672141561398573429367432134797451436744369246020383452113920326152184232839177875200942667637593603551591615616904951548284740167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (54662828775 : Int) * (711713542410893300252086654536473205679155299364636222964257366483395231586909138374567229478850379703625279235899448394775390625 : Int) * (38691404973261788297446252929198672141561398573429367432134797451436744369246020383452113920326152184232839177875200942667637593603551591615616904951548284740167 : Int) = (38904275505655361166474477133389811834415023715802976146057923369114257424886685762451750279728530789583003885633534380720555782318115234375 : Int) * 2253686084327 * 17168054256684949453461804513639026430444710032062276891465436633510999036761999946054128423134218629655411088733457128917426067066913329569432725921 := rfl
  have hBridge31 : (q11EdgeS003G037082F03LogY * q11EdgeS003G037082F03LogP6) = N3.frac (38904275505655361166474477133389811834415023715802976146057923369114257424886685762451750279728530789583003885633534380720555782318115234375) (38691404973261788297446252929198672141561398573429367432134797451436744369246020383452113920326152184232839177875200942667637593603551591615616904951548284740167) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2253686084327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2253686084327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5079100966689165755042929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (54662828775 : Int) * (54662828775 : Int) * (5079100966689165755042929 : Int) = (2988024849684968000625 : Int) * 2253686084327 * 2253686084327 := rfl
  have hBridge36 : (q11EdgeS003G037082F03LogY * q11EdgeS003G037082F03LogY) = N3.frac (2988024849684968000625) (5079100966689165755042929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS003G037082F03LogY ^ 2) = (q11EdgeS003G037082F03LogY * q11EdgeS003G037082F03LogY) := pow_two q11EdgeS003G037082F03LogY
  have hBridge38 : (q11EdgeS003G037082F03LogY ^ 2) = N3.frac (2988024849684968000625) (5079100966689165755042929) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5079100966689165755042929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5079100966689165755042929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5079100966689165755042929 - (2988024849684968000625 : Int) * 1) * (5079100966689165755042929 : Int) = (5076112941839480787042304 : Int) * 1 * 5079100966689165755042929 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS003G037082F03LogY ^ 2)) = N3.frac (5076112941839480787042304) (5079100966689165755042929) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (38691404973261788297446252929198672141561398573429367432134797451436744369246020383452113920326152184232839177875200942667637593603551591615616904951548284740167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5079100966689165755042929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (38668642897790645963121481765548623833147881879184112042471891645557158615469327125609321619581842222212307409445242212076102747330248204147483315262465656225792 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5076112941839480787042304 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (38904275505655361166474477133389811834415023715802976146057923369114257424886685762451750279728530789583003885633534380720555782318115234375 : Int) * 5079100966689165755042929 * (38668642897790645963121481765548623833147881879184112042471891645557158615469327125609321619581842222212307409445242212076102747330248204147483315262465656225792 : Int) = (38904275505655361166474477133389811834415023715802976146057923369114257424886685762451750279728530789583003885633534380720555782318115234375 : Int) * 38691404973261788297446252929198672141561398573429367432134797451436744369246020383452113920326152184232839177875200942667637593603551591615616904951548284740167 * (5076112941839480787042304 : Int) := rfl
  have hBridge49 : ((q11EdgeS003G037082F03LogY * q11EdgeS003G037082F03LogP6) / ((1 : Rat) - (q11EdgeS003G037082F03LogY ^ 2))) = N3.frac (38904275505655361166474477133389811834415023715802976146057923369114257424886685762451750279728530789583003885633534380720555782318115234375) (38668642897790645963121481765548623833147881879184112042471891645557158615469327125609321619581842222212307409445242212076102747330248204147483315262465656225792) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (38668642897790645963121481765548623833147881879184112042471891645557158615469327125609321619581842222212307409445242212076102747330248204147483315262465656225792 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (19334321448895322981560740882774311916573940939592056021235945822778579307734663562804660809790921111106153704722621106038051373665124102073741657631232828112896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (38904275505655361166474477133389811834415023715802976146057923369114257424886685762451750279728530789583003885633534380720555782318115234375 : Int) * (19334321448895322981560740882774311916573940939592056021235945822778579307734663562804660809790921111106153704722621106038051373665124102073741657631232828112896 : Int) = (38904275505655361166474477133389811834415023715802976146057923369114257424886685762451750279728530789583003885633534380720555782318115234375 : Int) * 1 * 38668642897790645963121481765548623833147881879184112042471891645557158615469327125609321619581842222212307409445242212076102747330248204147483315262465656225792 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS003G037082F03LogY * q11EdgeS003G037082F03LogP6) / ((1 : Rat) - (q11EdgeS003G037082F03LogY ^ 2)))) = N3.frac (38904275505655361166474477133389811834415023715802976146057923369114257424886685762451750279728530789583003885633534380720555782318115234375) (19334321448895322981560740882774311916573940939592056021235945822778579307734663562804660809790921111106153704722621106038051373665124102073741657631232828112896) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge60 : (q11EdgeS003G037082F03LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS003G037082F03LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS003G037082F03LogK : Rat) = N3.frac (5) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS003G037082F03LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((144271807069 : Int) * 1099511627776 - (1154174456551 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS003G037082F03LogUp - q11EdgeS003G037082F03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1154174456551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1154174456551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1154174456551 : Int) = (1 : Int) * 1099511627776 * (1154174456551 : Int) := rfl
  have hBridge76 : ((q11EdgeS003G037082F03LogUp - q11EdgeS003G037082F03LogDown) / q11EdgeS003G037082F03LogDown) = N3.frac (1) (1154174456551) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (586568017151111523794697877394950817487540449821746156529547807065034347933794919803842987125388035050521599782374853497034429960398188171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (19334321448895322981560740882774311916573940939592056021235945822778579307734663562804660809790921111106153704722621106038051373665124102073741657631232828112896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1488742751564939869580177047973622017576193452348588313635167828353950606695569094335958882353900925555173835263641825164929955772214555859678107637604927764692992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((28459826019344813692818865513607224840171022304993248841062790339683505138063434789229975355033201714041879265023741879381330772976027400 : Int) * 19334321448895322981560740882774311916573940939592056021235945822778579307734663562804660809790921111106153704722621106038051373665124102073741657631232828112896 - (38904275505655361166474477133389811834415023715802976146057923369114257424886685762451750279728530789583003885633534380720555782318115234375 : Int) * 586568017151111523794697877394950817487540449821746156529547807065034347933794919803842987125388035050521599782374853497034429960398188171) * (1488742751564939869580177047973622017576193452348588313635167828353950606695569094335958882353900925555173835263641825164929955772214555859678107637604927764692992 : Int) = (72232645589648101133583604738913820225461437550717103698040525039488115749408349660213148287754574739125628336760670703123695839566522240075099720214275958517925 : Int) * 586568017151111523794697877394950817487540449821746156529547807065034347933794919803842987125388035050521599782374853497034429960398188171 * 19334321448895322981560740882774311916573940939592056021235945822778579307734663562804660809790921111106153704722621106038051373665124102073741657631232828112896 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS003G037082F03LogY * q11EdgeS003G037082F03LogH0)) - ((2 : Rat) * ((q11EdgeS003G037082F03LogY * q11EdgeS003G037082F03LogP6) / ((1 : Rat) - (q11EdgeS003G037082F03LogY ^ 2))))) = N3.frac (72232645589648101133583604738913820225461437550717103698040525039488115749408349660213148287754574739125628336760670703123695839566522240075099720214275958517925) (1488742751564939869580177047973622017576193452348588313635167828353950606695569094335958882353900925555173835263641825164929955772214555859678107637604927764692992) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS003G037082F03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (1488742751564939869580177047973622017576193452348588313635167828353950606695569094335958882353900925555173835263641825164929955772214555859678107637604927764692992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (141977572590345370252626137540209008939380021319254714358822615466494618100697431024166000590696423106686957861293966785901065423222976289718447459946148659200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((72232645589648101133583604738913820225461437550717103698040525039488115749408349660213148287754574739125628336760670703123695839566522240075099720214275958517925 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 1488742751564939869580177047973622017576193452348588313635167828353950606695569094335958882353900925555173835263641825164929955772214555859678107637604927764692992) * (141977572590345370252626137540209008939380021319254714358822615466494618100697431024166000590696423106686957861293966785901065423222976289718447459946148659200000000000000000000 : Int) = (498945412609206580335202427812812539544664691746681805784778577175024422521868383611036210063915282261289767764608629930339565501779493016771402651283197994739512516292339121557 : Int) * 1488742751564939869580177047973622017576193452348588313635167828353950606695569094335958882353900925555173835263641825164929955772214555859678107637604927764692992 * 200000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS003G037082F03LogY * q11EdgeS003G037082F03LogH0)) - ((2 : Rat) * ((q11EdgeS003G037082F03LogY * q11EdgeS003G037082F03LogP6) / ((1 : Rat) - (q11EdgeS003G037082F03LogY ^ 2))))) + ((q11EdgeS003G037082F03LogK : Rat) * L2.lo)) = N3.frac (498945412609206580335202427812812539544664691746681805784778577175024422521868383611036210063915282261289767764608629930339565501779493016771402651283197994739512516292339121557) (141977572590345370252626137540209008939380021319254714358822615466494618100697431024166000590696423106686957861293966785901065423222976289718447459946148659200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (586568017151111523794697877394950817487540449821746156529547807065034347933794919803842987125388035050521599782374853497034429960398188171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (19334321448895322981560740882774311916573940939592056021235945822778579307734663562804660809790921111106153704722621106038051373665124102073741657631232828112896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1488742751564939869580177047973622017576193452348588313635167828353950606695569094335958882353900925555173835263641825164929955772214555859678107637604927764692992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((28459826019344813692818865513607224840171022304993248841062790339683505138063434789229975355033201714041879265023741879381330772976027400 : Int) * 19334321448895322981560740882774311916573940939592056021235945822778579307734663562804660809790921111106153704722621106038051373665124102073741657631232828112896 + (38904275505655361166474477133389811834415023715802976146057923369114257424886685762451750279728530789583003885633534380720555782318115234375 : Int) * 586568017151111523794697877394950817487540449821746156529547807065034347933794919803842987125388035050521599782374853497034429960398188171) * (1488742751564939869580177047973622017576193452348588313635167828353950606695569094335958882353900925555173835263641825164929955772214555859678107637604927764692992 : Int) = (72232645589648101139574863166784745845098507029259134720540438691721774075901269859056743931187124346543197879838864444719478437954086534706065310691265704611675 : Int) * 586568017151111523794697877394950817487540449821746156529547807065034347933794919803842987125388035050521599782374853497034429960398188171 * 19334321448895322981560740882774311916573940939592056021235945822778579307734663562804660809790921111106153704722621106038051373665124102073741657631232828112896 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS003G037082F03LogY * q11EdgeS003G037082F03LogH0)) + ((2 : Rat) * ((q11EdgeS003G037082F03LogY * q11EdgeS003G037082F03LogP6) / ((1 : Rat) - (q11EdgeS003G037082F03LogY ^ 2))))) = N3.frac (72232645589648101139574863166784745845098507029259134720540438691721774075901269859056743931187124346543197879838864444719478437954086534706065310691265704611675) (1488742751564939869580177047973622017576193452348588313635167828353950606695569094335958882353900925555173835263641825164929955772214555859678107637604927764692992) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (1488742751564939869580177047973622017576193452348588313635167828353950606695569094335958882353900925555173835263641825164929955772214555859678107637604927764692992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1154174456551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1488742751564939869580177047973622017576193452348588313635167828353950606695569094335958882353900925555173835263641825164929955772214555859678107637604927764692992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((72232645589648101139574863166784745845098507029259134720540438691721774075901269859056743931187124346543197879838864444719478437954086534706065310691265704611675 : Int) * 1154174456551 + (1 : Int) * 1488742751564939869580177047973622017576193452348588313635167828353950606695569094335958882353900925555173835263641825164929955772214555859678107637604927764692992) * (1488742751564939869580177047973622017576193452348588313635167828353950606695569094335958882353900925555173835263641825164929955772214555859678107637604927764692992 : Int) = (72232645590937977850253181802175185884323815924817509693704741422938723676675844077036819120296089909332313098706930737868611603001154238855012660877300421087067 : Int) * 1488742751564939869580177047973622017576193452348588313635167828353950606695569094335958882353900925555173835263641825164929955772214555859678107637604927764692992 * 1154174456551 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS003G037082F03LogY * q11EdgeS003G037082F03LogH0)) + ((2 : Rat) * ((q11EdgeS003G037082F03LogY * q11EdgeS003G037082F03LogP6) / ((1 : Rat) - (q11EdgeS003G037082F03LogY ^ 2))))) + ((q11EdgeS003G037082F03LogUp - q11EdgeS003G037082F03LogDown) / q11EdgeS003G037082F03LogDown)) = N3.frac (72232645590937977850253181802175185884323815924817509693704741422938723676675844077036819120296089909332313098706930737868611603001154238855012660877300421087067) (1488742751564939869580177047973622017576193452348588313635167828353950606695569094335958882353900925555173835263641825164929955772214555859678107637604927764692992) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS003G037082F03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (1488742751564939869580177047973622017576193452348588313635167828353950606695569094335958882353900925555173835263641825164929955772214555859678107637604927764692992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (141977572590345370252626137540209008939380021319254714358822615466494618100697431024166000590696423106686957861293966785901065423222976289718447459946148659200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((72232645590937977850253181802175185884323815924817509693704741422938723676675844077036819120296089909332313098706930737868611603001154238855012660877300421087067 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 1488742751564939869580177047973622017576193452348588313635167828353950606695569094335958882353900925555173835263641825164929955772214555859678107637604927764692992) * (141977572590345370252626137540209008939380021319254714358822615466494618100697431024166000590696423106686957861293966785901065423222976289718447459946148659200000000000000000000 : Int) = (498945412609329592565514135387760475126516962217679474631247043327710880107722278184113738432485549046137645188249430851066416482514589101805254534172382683485729532339628458603 : Int) * 1488742751564939869580177047973622017576193452348588313635167828353950606695569094335958882353900925555173835263641825164929955772214555859678107637604927764692992 * 100000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS003G037082F03LogY * q11EdgeS003G037082F03LogH0)) + ((2 : Rat) * ((q11EdgeS003G037082F03LogY * q11EdgeS003G037082F03LogP6) / ((1 : Rat) - (q11EdgeS003G037082F03LogY ^ 2))))) + ((q11EdgeS003G037082F03LogUp - q11EdgeS003G037082F03LogDown) / q11EdgeS003G037082F03LogDown)) + ((q11EdgeS003G037082F03LogK : Rat) * L2.hi)) = N3.frac (498945412609329592565514135387760475126516962217679474631247043327710880107722278184113738432485549046137645188249430851066416482514589101805254534172382683485729532339628458603) (141977572590345370252626137540209008939380021319254714358822615466494618100697431024166000590696423106686957861293966785901065423222976289718447459946148659200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (141977572590345370252626137540209008939380021319254714358822615466494618100697431024166000590696423106686957861293966785901065423222976289718447459946148659200000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (3863964376769 : Int) * 141977572590345370252626137540209008939380021319254714358822615466494618100697431024166000590696423106686957861293966785901065423222976289718447459946148659200000000000000000000 ≤ (498945412609206580335202427812812539544664691746681805784778577175024422521868383611036210063915282261289767764608629930339565501779493016771402651283197994739512516292339121557 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 87376993555827492819272879047971300403409378091843705827925229019885869469478315023774629766008779182539978500852839141281792863144975146019728107387513768515507821743001567232 rfl
  have hInt114 : (498945412609206580335202427812812539544664691746681805784778577175024422521868383611036210063915282261289767764608629930339565501779493016771402651283197994739512516292339121557 : Int) * 1099511627776 < ((3863964376769 : Int)+1) * 141977572590345370252626137540209008939380021319254714358822615466494618100697431024166000590696423106686957861293966785901065423222976289718447459946148659200000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 54600579034517877433353258492237708535970643227411008530897386446608748631219116000391370824687643924146979360441127644619272560078001143698719352558634890684492178256998432767 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS003G037082F03LogY * q11EdgeS003G037082F03LogH0)) - ((2 : Rat) * ((q11EdgeS003G037082F03LogY * q11EdgeS003G037082F03LogP6) / ((1 : Rat) - (q11EdgeS003G037082F03LogY ^ 2))))) + ((q11EdgeS003G037082F03LogK : Rat) * L2.lo))) = N3.frac (3863964376769) 1099511627776 := root129_rdn_cert (3863964376769 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (141977572590345370252626137540209008939380021319254714358822615466494618100697431024166000590696423106686957861293966785901065423222976289718447459946148659200000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((3863964376771 : Int)-1) * 141977572590345370252626137540209008939380021319254714358822615466494618100697431024166000590696423106686957861293966785901065423222976289718447459946148659200000000000000000000 < (498945412609329592565514135387760475126516962217679474631247043327710880107722278184113738432485549046137645188249430851066416482514589101805254534172382683485729532339628458603 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 80652798551863926167760911560941882192094428854536440063349749126790144322346686373120339617988034681671185316298331254008240947257394675071259596290344985620120189638360956927 rfl
  have hInt118 : (498945412609329592565514135387760475126516962217679474631247043327710880107722278184113738432485549046137645188249430851066416482514589101805254534172382683485729532339628458603 : Int) * 1099511627776 ≤ (3863964376771 : Int) * 141977572590345370252626137540209008939380021319254714358822615466494618100697431024166000590696423106686957861293966785901065423222976289718447459946148659200000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 61324774038481444084865225979267126747285592464718274295472866339704473778350744651045660972708388425015772544995635531892824475965581614647187863655803673579879810361639043072 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS003G037082F03LogY * q11EdgeS003G037082F03LogH0)) + ((2 : Rat) * ((q11EdgeS003G037082F03LogY * q11EdgeS003G037082F03LogP6) / ((1 : Rat) - (q11EdgeS003G037082F03LogY ^ 2))))) + ((q11EdgeS003G037082F03LogUp - q11EdgeS003G037082F03LogDown) / q11EdgeS003G037082F03LogDown)) + ((q11EdgeS003G037082F03LogK : Rat) * L2.hi))) = N3.frac (3863964376771) 1099511627776 := root129_rup_cert (3863964376771 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS003G037082F03LogPositive.lo = N3.frac (3863964376769) (1099511627776) := rfl
  have hBridge121 : q11EdgeS003G037082F03LogPositive.hi = N3.frac (3863964376771) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (3863964376769 : Int) * 1099511627776 = (3863964376769 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS003G037082F03LogY * q11EdgeS003G037082F03LogH0)) - ((2 : Rat) * ((q11EdgeS003G037082F03LogY * q11EdgeS003G037082F03LogP6) / ((1 : Rat) - (q11EdgeS003G037082F03LogY ^ 2))))) + ((q11EdgeS003G037082F03LogK : Rat) * L2.lo))) = q11EdgeS003G037082F03LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (3863964376771 : Int) * 1099511627776 = (3863964376771 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS003G037082F03LogY * q11EdgeS003G037082F03LogH0)) + ((2 : Rat) * ((q11EdgeS003G037082F03LogY * q11EdgeS003G037082F03LogP6) / ((1 : Rat) - (q11EdgeS003G037082F03LogY ^ 2))))) + ((q11EdgeS003G037082F03LogUp - q11EdgeS003G037082F03LogDown) / q11EdgeS003G037082F03LogDown)) + ((q11EdgeS003G037082F03LogK : Rat) * L2.hi))) = q11EdgeS003G037082F03LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS003G037082F03LogValue : QI := ⟨((3863964376769 : Rat) / 1099511627776), ((3863964376771 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G037082F03LogValue_exact : logI q11EdgeS003G037082F03LogArgument = q11EdgeS003G037082F03LogValue := by
  refine q11LogI082_exact q11EdgeS003G037082F03LogArgument q11EdgeS003G037082F03LogK q11EdgeS003G037082F03LogPositive q11EdgeS003G037082F03LogValue q11EdgeS003G037082F03LogK_exact q11EdgeS003G037082F03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G037082F03LogArgument = N3.frac (934459332953120279802542239785247587787929001) (27818825840013550286627689322685000025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (27818825840013550286627689322685000025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27818825840013550286627689322685000024999999 rfl
  have hInt7 : (0 : Int) * 27818825840013550286627689322685000025000000 < (934459332953120279802542239785247587787929001 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 934459332953120279802542239785247587787929000 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G037082F03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G037082F03LogPositive.lo = N3.frac (3863964376769) (1099511627776) := rfl
  have hBridge10 : q11EdgeS003G037082F03LogPositive.hi = N3.frac (3863964376771) (1099511627776) := rfl
  have hBridge11 : q11EdgeS003G037082F03LogValue.lo = N3.frac (3863964376769) (1099511627776) := rfl
  have hBridge12 : q11EdgeS003G037082F03LogValue.hi = N3.frac (3863964376771) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3863964376769 : Int) * 1099511627776 = (3863964376769 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS003G037082F03LogPositive.lo = q11EdgeS003G037082F03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3863964376771 : Int) * 1099511627776 = (3863964376771 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS003G037082F03LogPositive.hi = q11EdgeS003G037082F03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G037082F03AtanMagnitude : Rat := ((30451036022028013839501 : Rat) / 2682114490150000000000)
def q11EdgeS003G037082F03AtanReduced : Rat := ((2682114490150000000000 : Rat) / 30451036022028013839501)
def q11EdgeS003G037082F03AtanRatio : Rat := ((2682114490150000000000 : Rat) / 30451036022028013839501)
def q11EdgeS003G037082F03AtanDown : Rat := ((48422261673 : Rat) / 549755813888)
def q11EdgeS003G037082F03AtanUp : Rat := ((96844523347 : Rat) / 1099511627776)
def q11EdgeS003G037082F03AtanIndex : Nat := 0
theorem q11EdgeS003G037082F03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G037082F03AtanArgument = q11EdgeS003G037082F03AtanMagnitude := by
  have hBridge1 : q11EdgeS003G037082F03AtanArgument = N3.frac (30451036022028013839501) (2682114490150000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (2682114490150000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2682114490149999999999 rfl
  have hInt5 : (0 : Int) * 2682114490150000000000 ≤ (30451036022028013839501 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 30451036022028013839501 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G037082F03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G037082F03AtanMagnitude = N3.frac (30451036022028013839501) (2682114490150000000000) := rfl
  have hInt8 : (2682114490150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2682114490150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (30451036022028013839501 : Int) * 2682114490150000000000 = (30451036022028013839501 : Int) * 2682114490150000000000 := rfl
  have hBridge11 : q11EdgeS003G037082F03AtanArgument = q11EdgeS003G037082F03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G037082F03AtanReduced_exact : q11AtanPArg082 q11EdgeS003G037082F03AtanMagnitude = q11EdgeS003G037082F03AtanReduced := by
  have hBridge1 : q11EdgeS003G037082F03AtanMagnitude = N3.frac (30451036022028013839501) (2682114490150000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (2682114490150000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2682114490149999999999 rfl
  have hInt5 : (1 : Int) * 2682114490150000000000 < (30451036022028013839501 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27768921531878013839500 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G037082F03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2682114490150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (30451036022028013839501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (30451036022028013839501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 2682114490150000000000 * (30451036022028013839501 : Int) = (2682114490150000000000 : Int) * 1 * (30451036022028013839501 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G037082F03AtanMagnitude) = N3.frac (2682114490150000000000) (30451036022028013839501) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G037082F03AtanReduced = N3.frac (2682114490150000000000) (30451036022028013839501) := rfl
  have hInt14 : (30451036022028013839501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (30451036022028013839501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2682114490150000000000 : Int) * 30451036022028013839501 = (2682114490150000000000 : Int) * 30451036022028013839501 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G037082F03AtanMagnitude) = q11EdgeS003G037082F03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G037082F03AtanIndex_exact : atIdx q11EdgeS003G037082F03AtanReduced = q11EdgeS003G037082F03AtanIndex := by
  have hBridge1 : q11EdgeS003G037082F03AtanReduced = N3.frac (2682114490150000000000) (30451036022028013839501) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (30451036022028013839501 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 30451036022028013839500 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (2682114490150000000000 : Int) * 8 < (1 : Int) * 30451036022028013839501 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8994120100828013839500 rfl
  have hBridge13 : q11EdgeS003G037082F03AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS003G037082F03AtanIndex]
theorem q11EdgeS003G037082F03AtanRatio_exact : (q11EdgeS003G037082F03AtanReduced - (q11EdgeS003G037082F03AtanIndex : Rat) / 4) / (1 + q11EdgeS003G037082F03AtanReduced * ((q11EdgeS003G037082F03AtanIndex : Rat) / 4)) = q11EdgeS003G037082F03AtanRatio := by
  have hBridge1 : q11EdgeS003G037082F03AtanReduced = N3.frac (2682114490150000000000) (30451036022028013839501) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS003G037082F03AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS003G037082F03AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS003G037082F03AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G037082F03AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (30451036022028013839501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (30451036022028013839501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((2682114490150000000000 : Int) * 1 - (0 : Int) * 30451036022028013839501) * (30451036022028013839501 : Int) = (2682114490150000000000 : Int) * 30451036022028013839501 * 1 := rfl
  have hBridge16 : (q11EdgeS003G037082F03AtanReduced - ((q11EdgeS003G037082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (2682114490150000000000) (30451036022028013839501) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (30451036022028013839501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2682114490150000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 30451036022028013839501 * 1 := rfl
  have hBridge22 : (q11EdgeS003G037082F03AtanReduced * ((q11EdgeS003G037082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G037082F03AtanReduced * ((q11EdgeS003G037082F03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (30451036022028013839501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (30451036022028013839501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (2682114490150000000000 : Int) * 1 * (30451036022028013839501 : Int) = (2682114490150000000000 : Int) * 30451036022028013839501 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G037082F03AtanReduced - ((q11EdgeS003G037082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G037082F03AtanReduced * ((q11EdgeS003G037082F03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (2682114490150000000000) (30451036022028013839501) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G037082F03AtanRatio = N3.frac (2682114490150000000000) (30451036022028013839501) := rfl
  have hInt35 : (30451036022028013839501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (30451036022028013839501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (2682114490150000000000 : Int) * 30451036022028013839501 = (2682114490150000000000 : Int) * 30451036022028013839501 := rfl
  have hBridge38 : ((q11EdgeS003G037082F03AtanReduced - ((q11EdgeS003G037082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G037082F03AtanReduced * ((q11EdgeS003G037082F03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G037082F03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G037082F03AtanDown_exact : rdn q11EdgeS003G037082F03AtanRatio = q11EdgeS003G037082F03AtanDown := by
  have hBridge1 : q11EdgeS003G037082F03AtanRatio = N3.frac (2682114490150000000000) (30451036022028013839501) := rfl
  have hInt2 : 0 < (30451036022028013839501 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (96844523346 : Int) * 30451036022028013839501 ≤ (2682114490150000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1243861860834308509654 rfl
  have hInt4 : (2682114490150000000000 : Int) * 1099511627776 < ((96844523346 : Int)+1) * 30451036022028013839501 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29207174161193705329846 rfl
  have hBridge5 : (rdn q11EdgeS003G037082F03AtanRatio) = N3.frac (96844523346) 1099511627776 := root129_rdn_cert (96844523346 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G037082F03AtanDown = N3.frac (48422261673) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (96844523346 : Int) * 549755813888 = (48422261673 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G037082F03AtanRatio) = q11EdgeS003G037082F03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G037082F03AtanUp_exact : rup q11EdgeS003G037082F03AtanRatio = q11EdgeS003G037082F03AtanUp := by
  have hBridge1 : q11EdgeS003G037082F03AtanRatio = N3.frac (2682114490150000000000) (30451036022028013839501) := rfl
  have hInt2 : 0 < (30451036022028013839501 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((96844523347 : Int)-1) * 30451036022028013839501 < (2682114490150000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1243861860834308509653 rfl
  have hInt4 : (2682114490150000000000 : Int) * 1099511627776 ≤ (96844523347 : Int) * 30451036022028013839501 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29207174161193705329847 rfl
  have hBridge5 : (rup q11EdgeS003G037082F03AtanRatio) = N3.frac (96844523347) 1099511627776 := root129_rup_cert (96844523347 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G037082F03AtanUp = N3.frac (96844523347) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (96844523347 : Int) * 1099511627776 = (96844523347 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G037082F03AtanRatio) = q11EdgeS003G037082F03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G037082F03AtanH0 : Rat := ((968366392879252827474504720798691954937127662427204349426119438006062515191341436106586744506367530902684393682077963373 : Rat) / (385 * 2 ^ 390))
def q11EdgeS003G037082F03AtanH1 : Rat := ((3197453865017165276298843775059962140304230393739240804467935376942168118869208877451362683942569 : Rat) / (1155 * 2 ^ 312))
def q11EdgeS003G037082F03AtanH2 : Rat := ((2114028858450801296161896401829352473746280001284463987246924970970623693 : Rat) / (385 * 2 ^ 234))
def q11EdgeS003G037082F03AtanH3 : Rat := ((998757992821513381111906720472229331025112065255 : Rat) / (77 * 2 ^ 156))
def q11EdgeS003G037082F03AtanH4 : Rat := ((3303443565110473867611623 : Rat) / (99 * 2 ^ 78))
def q11EdgeS003G037082F03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G037082F03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G037082F03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G037082F03AtanP1 : Rat := ((2344715425528484758929 : Rat) / (1 * 2 ^ 78))
def q11EdgeS003G037082F03AtanP2 : Rat := ((5497690426711223357555761700070243245227041 : Rat) / (1 * 2 ^ 156))
def q11EdgeS003G037082F03AtanP3 : Rat := ((12890519548290083026908036774195453613322494363627628392756999089 : Rat) / (1 * 2 ^ 234))
def q11EdgeS003G037082F03AtanP4 : Rat := ((30224600027952233163669610383560210486892589144637799665160002497759426218227637615681 : Rat) / (1 * 2 ^ 312))
def q11EdgeS003G037082F03AtanP5 : Rat := ((70868085915968272721550467675102924989422987149541732601381042818598135433269186306374857790393345635165649 : Rat) / (1 * 2 ^ 390))
def q11EdgeS003G037082F03AtanP6 : Rat := ((166165494224848766161886264234638842337702016227405259350220134826018365493082781591936063784805198983392004520522117396746829921 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS003G037082F03AtanH6_exact : hsum (-q11EdgeS003G037082F03AtanDown ^ 2) 6 0 = q11EdgeS003G037082F03AtanH6 := by
  have hBridge1 : q11EdgeS003G037082F03AtanDown = N3.frac (48422261673) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (48422261673 : Int) * (48422261673 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2344715425528484758929 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G037082F03AtanDown * q11EdgeS003G037082F03AtanDown) = N3.frac (2344715425528484758929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G037082F03AtanDown ^ 2) = (q11EdgeS003G037082F03AtanDown * q11EdgeS003G037082F03AtanDown) := pow_two q11EdgeS003G037082F03AtanDown
  have hBridge8 : (q11EdgeS003G037082F03AtanDown ^ 2) = N3.frac (2344715425528484758929) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G037082F03AtanDown ^ 2)) = N3.frac (-2344715425528484758929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2344715425528484758929) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G037082F03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G037082F03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G037082F03AtanH5_exact : hsum (-q11EdgeS003G037082F03AtanDown ^ 2) 5 1 = q11EdgeS003G037082F03AtanH5 := by
  have hBridge1 : q11EdgeS003G037082F03AtanDown = N3.frac (48422261673) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (48422261673 : Int) * (48422261673 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2344715425528484758929 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G037082F03AtanDown * q11EdgeS003G037082F03AtanDown) = N3.frac (2344715425528484758929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G037082F03AtanDown ^ 2) = (q11EdgeS003G037082F03AtanDown * q11EdgeS003G037082F03AtanDown) := pow_two q11EdgeS003G037082F03AtanDown
  have hBridge8 : (q11EdgeS003G037082F03AtanDown ^ 2) = N3.frac (2344715425528484758929) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G037082F03AtanDown ^ 2)) = N3.frac (-2344715425528484758929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2344715425528484758929) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G037082F03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G037082F03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-2344715425528484758929 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G037082F03AtanDown ^ 2)) * q11EdgeS003G037082F03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G037082F03AtanDown ^ 2)) * q11EdgeS003G037082F03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G037082F03AtanDown ^ 2)) * q11EdgeS003G037082F03AtanH6)) = q11EdgeS003G037082F03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G037082F03AtanDown ^ 2) 5 0 q11EdgeS003G037082F03AtanH6 q11EdgeS003G037082F03AtanH5 q11EdgeS003G037082F03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_3367b23523ede10f : q11EdgeS003G037082F03AtanH4 = N3.frac (3303443565110473867611623) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS003G037082F03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G037082F03AtanH4_exact : hsum (-q11EdgeS003G037082F03AtanDown ^ 2) 4 2 = q11EdgeS003G037082F03AtanH4 := by
  have hBridge1 : q11EdgeS003G037082F03AtanDown = N3.frac (48422261673) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (48422261673 : Int) * (48422261673 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2344715425528484758929 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G037082F03AtanDown * q11EdgeS003G037082F03AtanDown) = N3.frac (2344715425528484758929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G037082F03AtanDown ^ 2) = (q11EdgeS003G037082F03AtanDown * q11EdgeS003G037082F03AtanDown) := pow_two q11EdgeS003G037082F03AtanDown
  have hBridge8 : (q11EdgeS003G037082F03AtanDown ^ 2) = N3.frac (2344715425528484758929) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G037082F03AtanDown ^ 2)) = N3.frac (-2344715425528484758929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2344715425528484758929) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G037082F03AtanH4 = N3.frac (3303443565110473867611623) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_3367b23523ede10f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G037082F03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-2344715425528484758929 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-2344715425528484758929 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G037082F03AtanDown ^ 2)) * q11EdgeS003G037082F03AtanH5) = N3.frac (-2344715425528484758929) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-2344715425528484758929 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3303443565110473867611623 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G037082F03AtanDown ^ 2)) * q11EdgeS003G037082F03AtanH5)) = N3.frac (3303443565110473867611623) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3303443565110473867611623 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3303443565110473867611623 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G037082F03AtanDown ^ 2)) * q11EdgeS003G037082F03AtanH5)) = q11EdgeS003G037082F03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G037082F03AtanDown ^ 2) 4 1 q11EdgeS003G037082F03AtanH5 q11EdgeS003G037082F03AtanH4 q11EdgeS003G037082F03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_c7043d50f95eb8c1 : q11EdgeS003G037082F03AtanH3 = N3.frac (998757992821513381111906720472229331025112065255) (((77 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS003G037082F03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G037082F03AtanH3_exact : hsum (-q11EdgeS003G037082F03AtanDown ^ 2) 3 3 = q11EdgeS003G037082F03AtanH3 := by
  have hBridge1 : q11EdgeS003G037082F03AtanDown = N3.frac (48422261673) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (48422261673 : Int) * (48422261673 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2344715425528484758929 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G037082F03AtanDown * q11EdgeS003G037082F03AtanDown) = N3.frac (2344715425528484758929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G037082F03AtanDown ^ 2) = (q11EdgeS003G037082F03AtanDown * q11EdgeS003G037082F03AtanDown) := pow_two q11EdgeS003G037082F03AtanDown
  have hBridge8 : (q11EdgeS003G037082F03AtanDown ^ 2) = N3.frac (2344715425528484758929) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G037082F03AtanDown ^ 2)) = N3.frac (-2344715425528484758929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2344715425528484758929) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G037082F03AtanH3 = N3.frac (998757992821513381111906720472229331025112065255) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_c7043d50f95eb8c1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G037082F03AtanH4 = N3.frac (3303443565110473867611623) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_3367b23523ede10f
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-2344715425528484758929 : Int) * (3303443565110473867611623 : Int) * (((11 * 2 ^ 156 : Nat) : Int) : Int) = (-860626120497482164732371717173606426905936863 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G037082F03AtanDown ^ 2)) * q11EdgeS003G037082F03AtanH4) = N3.frac (-860626120497482164732371717173606426905936863) (((11 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 156 : Nat) : Int) + (-860626120497482164732371717173606426905936863 : Int) * 7) * (((77 * 2 ^ 156 : Nat) : Int) : Int) = (998757992821513381111906720472229331025112065255 : Int) * 7 * ((11 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G037082F03AtanDown ^ 2)) * q11EdgeS003G037082F03AtanH4)) = N3.frac (998757992821513381111906720472229331025112065255) (((77 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (998757992821513381111906720472229331025112065255 : Int) * ((77 * 2 ^ 156 : Nat) : Int) = (998757992821513381111906720472229331025112065255 : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G037082F03AtanDown ^ 2)) * q11EdgeS003G037082F03AtanH4)) = q11EdgeS003G037082F03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G037082F03AtanDown ^ 2) 3 2 q11EdgeS003G037082F03AtanH4 q11EdgeS003G037082F03AtanH3 q11EdgeS003G037082F03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_af4c2462c8198d8a : q11EdgeS003G037082F03AtanH2 = N3.frac (2114028858450801296161896401829352473746280001284463987246924970970623693) (((385 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS003G037082F03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G037082F03AtanH2_exact : hsum (-q11EdgeS003G037082F03AtanDown ^ 2) 2 4 = q11EdgeS003G037082F03AtanH2 := by
  have hBridge1 : q11EdgeS003G037082F03AtanDown = N3.frac (48422261673) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (48422261673 : Int) * (48422261673 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2344715425528484758929 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G037082F03AtanDown * q11EdgeS003G037082F03AtanDown) = N3.frac (2344715425528484758929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G037082F03AtanDown ^ 2) = (q11EdgeS003G037082F03AtanDown * q11EdgeS003G037082F03AtanDown) := pow_two q11EdgeS003G037082F03AtanDown
  have hBridge8 : (q11EdgeS003G037082F03AtanDown ^ 2) = N3.frac (2344715425528484758929) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G037082F03AtanDown ^ 2)) = N3.frac (-2344715425528484758929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2344715425528484758929) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G037082F03AtanH2 = N3.frac (2114028858450801296161896401829352473746280001284463987246924970970623693) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_af4c2462c8198d8a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G037082F03AtanH3 = N3.frac (998757992821513381111906720472229331025112065255) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_c7043d50f95eb8c1
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-2344715425528484758929 : Int) * (998757992821513381111906720472229331025112065255 : Int) * (((77 * 2 ^ 234 : Nat) : Int) : Int) = (-2341803272138470073601680750394273121732312428803014348626497991911895 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G037082F03AtanDown ^ 2)) * q11EdgeS003G037082F03AtanH3) = N3.frac (-2341803272138470073601680750394273121732312428803014348626497991911895) (((77 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 234 : Nat) : Int) + (-2341803272138470073601680750394273121732312428803014348626497991911895 : Int) * 5) * (((385 * 2 ^ 234 : Nat) : Int) : Int) = (2114028858450801296161896401829352473746280001284463987246924970970623693 : Int) * 5 * ((77 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G037082F03AtanDown ^ 2)) * q11EdgeS003G037082F03AtanH3)) = N3.frac (2114028858450801296161896401829352473746280001284463987246924970970623693) (((385 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (2114028858450801296161896401829352473746280001284463987246924970970623693 : Int) * ((385 * 2 ^ 234 : Nat) : Int) = (2114028858450801296161896401829352473746280001284463987246924970970623693 : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G037082F03AtanDown ^ 2)) * q11EdgeS003G037082F03AtanH3)) = q11EdgeS003G037082F03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G037082F03AtanDown ^ 2) 2 3 q11EdgeS003G037082F03AtanH3 q11EdgeS003G037082F03AtanH2 q11EdgeS003G037082F03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_18f5886350fc72ed : q11EdgeS003G037082F03AtanH1 = N3.frac (3197453865017165276298843775059962140304230393739240804467935376942168118869208877451362683942569) (((1155 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS003G037082F03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G037082F03AtanH1_exact : hsum (-q11EdgeS003G037082F03AtanDown ^ 2) 1 5 = q11EdgeS003G037082F03AtanH1 := by
  have hBridge1 : q11EdgeS003G037082F03AtanDown = N3.frac (48422261673) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (48422261673 : Int) * (48422261673 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2344715425528484758929 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G037082F03AtanDown * q11EdgeS003G037082F03AtanDown) = N3.frac (2344715425528484758929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G037082F03AtanDown ^ 2) = (q11EdgeS003G037082F03AtanDown * q11EdgeS003G037082F03AtanDown) := pow_two q11EdgeS003G037082F03AtanDown
  have hBridge8 : (q11EdgeS003G037082F03AtanDown ^ 2) = N3.frac (2344715425528484758929) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G037082F03AtanDown ^ 2)) = N3.frac (-2344715425528484758929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2344715425528484758929) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G037082F03AtanH1 = N3.frac (3197453865017165276298843775059962140304230393739240804467935376942168118869208877451362683942569) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_18f5886350fc72ed
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G037082F03AtanH2 = N3.frac (2114028858450801296161896401829352473746280001284463987246924970970623693) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_af4c2462c8198d8a
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-2344715425528484758929 : Int) * (2114028858450801296161896401829352473746280001284463987246924970970623693 : Int) * (((385 * 2 ^ 312 : Nat) : Int) : Int) = (-4956796074421967434348112578030281515831068112064675111744222023905671868527524910535880704797 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G037082F03AtanDown ^ 2)) * q11EdgeS003G037082F03AtanH2) = N3.frac (-4956796074421967434348112578030281515831068112064675111744222023905671868527524910535880704797) (((385 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 312 : Nat) : Int) + (-4956796074421967434348112578030281515831068112064675111744222023905671868527524910535880704797 : Int) * 3) * (((1155 * 2 ^ 312 : Nat) : Int) : Int) = (3197453865017165276298843775059962140304230393739240804467935376942168118869208877451362683942569 : Int) * 3 * ((385 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G037082F03AtanDown ^ 2)) * q11EdgeS003G037082F03AtanH2)) = N3.frac (3197453865017165276298843775059962140304230393739240804467935376942168118869208877451362683942569) (((1155 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (3197453865017165276298843775059962140304230393739240804467935376942168118869208877451362683942569 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) = (3197453865017165276298843775059962140304230393739240804467935376942168118869208877451362683942569 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G037082F03AtanDown ^ 2)) * q11EdgeS003G037082F03AtanH2)) = q11EdgeS003G037082F03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G037082F03AtanDown ^ 2) 1 4 q11EdgeS003G037082F03AtanH2 q11EdgeS003G037082F03AtanH1 q11EdgeS003G037082F03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_1bac8b1498f87c51 : q11EdgeS003G037082F03AtanH0 = N3.frac (968366392879252827474504720798691954937127662427204349426119438006062515191341436106586744506367530902684393682077963373) (((385 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS003G037082F03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G037082F03AtanH0_exact : hsum (-q11EdgeS003G037082F03AtanDown ^ 2) 0 6 = q11EdgeS003G037082F03AtanH0 := by
  have hBridge1 : q11EdgeS003G037082F03AtanDown = N3.frac (48422261673) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (48422261673 : Int) * (48422261673 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2344715425528484758929 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G037082F03AtanDown * q11EdgeS003G037082F03AtanDown) = N3.frac (2344715425528484758929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G037082F03AtanDown ^ 2) = (q11EdgeS003G037082F03AtanDown * q11EdgeS003G037082F03AtanDown) := pow_two q11EdgeS003G037082F03AtanDown
  have hBridge8 : (q11EdgeS003G037082F03AtanDown ^ 2) = N3.frac (2344715425528484758929) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G037082F03AtanDown ^ 2)) = N3.frac (-2344715425528484758929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2344715425528484758929) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G037082F03AtanH0 = N3.frac (968366392879252827474504720798691954937127662427204349426119438006062515191341436106586744506367530902684393682077963373) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_1bac8b1498f87c51
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G037082F03AtanH1 = N3.frac (3197453865017165276298843775059962140304230393739240804467935376942168118869208877451362683942569) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_18f5886350fc72ed
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-2344715425528484758929 : Int) * (3197453865017165276298843775059962140304230393739240804467935376942168118869208877451362683942569 : Int) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (-2499039799907140316050827268846689220037113197064256472126511474552069258349833358660776013996790486790919999081982867 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G037082F03AtanDown ^ 2)) * q11EdgeS003G037082F03AtanH1) = N3.frac (-2499039799907140316050827268846689220037113197064256472126511474552069258349833358660776013996790486790919999081982867) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 390 : Nat) : Int) + (-2499039799907140316050827268846689220037113197064256472126511474552069258349833358660776013996790486790919999081982867 : Int) * 1) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (968366392879252827474504720798691954937127662427204349426119438006062515191341436106586744506367530902684393682077963373 : Int) * 1 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G037082F03AtanDown ^ 2)) * q11EdgeS003G037082F03AtanH1)) = N3.frac (968366392879252827474504720798691954937127662427204349426119438006062515191341436106586744506367530902684393682077963373) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (968366392879252827474504720798691954937127662427204349426119438006062515191341436106586744506367530902684393682077963373 : Int) * ((385 * 2 ^ 390 : Nat) : Int) = (968366392879252827474504720798691954937127662427204349426119438006062515191341436106586744506367530902684393682077963373 : Int) * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G037082F03AtanDown ^ 2)) * q11EdgeS003G037082F03AtanH1)) = q11EdgeS003G037082F03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G037082F03AtanDown ^ 2) 0 5 q11EdgeS003G037082F03AtanH1 q11EdgeS003G037082F03AtanH0 q11EdgeS003G037082F03AtanH1_exact hBridge33
theorem q11EdgeS003G037082F03AtanP0_exact : (q11EdgeS003G037082F03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G037082F03AtanP0 := by
  have hBridge1 : q11EdgeS003G037082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G037082F03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_c1c61a558e12c6a0 : q11EdgeS003G037082F03AtanP1 = N3.frac (2344715425528484758929) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS003G037082F03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G037082F03AtanP1_exact : (q11EdgeS003G037082F03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G037082F03AtanP1 := by
  have hBridge1 : q11EdgeS003G037082F03AtanP1 = N3.frac (2344715425528484758929) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_c1c61a558e12c6a0
  have hBridge2 : q11EdgeS003G037082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G037082F03AtanDown = N3.frac (48422261673) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (48422261673 : Int) * (48422261673 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2344715425528484758929 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G037082F03AtanDown * q11EdgeS003G037082F03AtanDown) = N3.frac (2344715425528484758929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G037082F03AtanDown ^ 2) = (q11EdgeS003G037082F03AtanDown * q11EdgeS003G037082F03AtanDown) := pow_two q11EdgeS003G037082F03AtanDown
  have hBridge10 : (q11EdgeS003G037082F03AtanDown ^ 2) = N3.frac (2344715425528484758929) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (2344715425528484758929 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2344715425528484758929 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G037082F03AtanP0 * (q11EdgeS003G037082F03AtanDown ^ 2)) = N3.frac (2344715425528484758929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2344715425528484758929 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (2344715425528484758929 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G037082F03AtanP0 * (q11EdgeS003G037082F03AtanDown ^ 2)) = q11EdgeS003G037082F03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G037082F03AtanDown ^ 2) 0 q11EdgeS003G037082F03AtanP0 q11EdgeS003G037082F03AtanP1 q11EdgeS003G037082F03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_82f1e44461746c11 : q11EdgeS003G037082F03AtanP2 = N3.frac (5497690426711223357555761700070243245227041) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS003G037082F03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G037082F03AtanP2_exact : (q11EdgeS003G037082F03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G037082F03AtanP2 := by
  have hBridge1 : q11EdgeS003G037082F03AtanP2 = N3.frac (5497690426711223357555761700070243245227041) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_82f1e44461746c11
  have hBridge2 : q11EdgeS003G037082F03AtanP1 = N3.frac (2344715425528484758929) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_c1c61a558e12c6a0
  have hBridge3 : q11EdgeS003G037082F03AtanDown = N3.frac (48422261673) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (48422261673 : Int) * (48422261673 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2344715425528484758929 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G037082F03AtanDown * q11EdgeS003G037082F03AtanDown) = N3.frac (2344715425528484758929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G037082F03AtanDown ^ 2) = (q11EdgeS003G037082F03AtanDown * q11EdgeS003G037082F03AtanDown) := pow_two q11EdgeS003G037082F03AtanDown
  have hBridge10 : (q11EdgeS003G037082F03AtanDown ^ 2) = N3.frac (2344715425528484758929) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2344715425528484758929 : Int) * (2344715425528484758929 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (5497690426711223357555761700070243245227041 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G037082F03AtanP1 * (q11EdgeS003G037082F03AtanDown ^ 2)) = N3.frac (5497690426711223357555761700070243245227041) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5497690426711223357555761700070243245227041 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (5497690426711223357555761700070243245227041 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G037082F03AtanP1 * (q11EdgeS003G037082F03AtanDown ^ 2)) = q11EdgeS003G037082F03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G037082F03AtanDown ^ 2) 1 q11EdgeS003G037082F03AtanP1 q11EdgeS003G037082F03AtanP2 q11EdgeS003G037082F03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_7ebddd0a28846d8f : q11EdgeS003G037082F03AtanP3 = N3.frac (12890519548290083026908036774195453613322494363627628392756999089) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS003G037082F03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G037082F03AtanP3_exact : (q11EdgeS003G037082F03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G037082F03AtanP3 := by
  have hBridge1 : q11EdgeS003G037082F03AtanP3 = N3.frac (12890519548290083026908036774195453613322494363627628392756999089) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_7ebddd0a28846d8f
  have hBridge2 : q11EdgeS003G037082F03AtanP2 = N3.frac (5497690426711223357555761700070243245227041) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_82f1e44461746c11
  have hBridge3 : q11EdgeS003G037082F03AtanDown = N3.frac (48422261673) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (48422261673 : Int) * (48422261673 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2344715425528484758929 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G037082F03AtanDown * q11EdgeS003G037082F03AtanDown) = N3.frac (2344715425528484758929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G037082F03AtanDown ^ 2) = (q11EdgeS003G037082F03AtanDown * q11EdgeS003G037082F03AtanDown) := pow_two q11EdgeS003G037082F03AtanDown
  have hBridge10 : (q11EdgeS003G037082F03AtanDown ^ 2) = N3.frac (2344715425528484758929) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5497690426711223357555761700070243245227041 : Int) * (2344715425528484758929 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (12890519548290083026908036774195453613322494363627628392756999089 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G037082F03AtanP2 * (q11EdgeS003G037082F03AtanDown ^ 2)) = N3.frac (12890519548290083026908036774195453613322494363627628392756999089) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (12890519548290083026908036774195453613322494363627628392756999089 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (12890519548290083026908036774195453613322494363627628392756999089 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G037082F03AtanP2 * (q11EdgeS003G037082F03AtanDown ^ 2)) = q11EdgeS003G037082F03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G037082F03AtanDown ^ 2) 2 q11EdgeS003G037082F03AtanP2 q11EdgeS003G037082F03AtanP3 q11EdgeS003G037082F03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_e6aa33ad49c043f5 : q11EdgeS003G037082F03AtanP4 = N3.frac (30224600027952233163669610383560210486892589144637799665160002497759426218227637615681) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS003G037082F03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G037082F03AtanP4_exact : (q11EdgeS003G037082F03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G037082F03AtanP4 := by
  have hBridge1 : q11EdgeS003G037082F03AtanP4 = N3.frac (30224600027952233163669610383560210486892589144637799665160002497759426218227637615681) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_e6aa33ad49c043f5
  have hBridge2 : q11EdgeS003G037082F03AtanP3 = N3.frac (12890519548290083026908036774195453613322494363627628392756999089) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_7ebddd0a28846d8f
  have hBridge3 : q11EdgeS003G037082F03AtanDown = N3.frac (48422261673) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (48422261673 : Int) * (48422261673 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2344715425528484758929 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G037082F03AtanDown * q11EdgeS003G037082F03AtanDown) = N3.frac (2344715425528484758929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G037082F03AtanDown ^ 2) = (q11EdgeS003G037082F03AtanDown * q11EdgeS003G037082F03AtanDown) := pow_two q11EdgeS003G037082F03AtanDown
  have hBridge10 : (q11EdgeS003G037082F03AtanDown ^ 2) = N3.frac (2344715425528484758929) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (12890519548290083026908036774195453613322494363627628392756999089 : Int) * (2344715425528484758929 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (30224600027952233163669610383560210486892589144637799665160002497759426218227637615681 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G037082F03AtanP3 * (q11EdgeS003G037082F03AtanDown ^ 2)) = N3.frac (30224600027952233163669610383560210486892589144637799665160002497759426218227637615681) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (30224600027952233163669610383560210486892589144637799665160002497759426218227637615681 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (30224600027952233163669610383560210486892589144637799665160002497759426218227637615681 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G037082F03AtanP3 * (q11EdgeS003G037082F03AtanDown ^ 2)) = q11EdgeS003G037082F03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G037082F03AtanDown ^ 2) 3 q11EdgeS003G037082F03AtanP3 q11EdgeS003G037082F03AtanP4 q11EdgeS003G037082F03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_67873611e630239d : q11EdgeS003G037082F03AtanP5 = N3.frac (70868085915968272721550467675102924989422987149541732601381042818598135433269186306374857790393345635165649) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS003G037082F03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G037082F03AtanP5_exact : (q11EdgeS003G037082F03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G037082F03AtanP5 := by
  have hBridge1 : q11EdgeS003G037082F03AtanP5 = N3.frac (70868085915968272721550467675102924989422987149541732601381042818598135433269186306374857790393345635165649) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_67873611e630239d
  have hBridge2 : q11EdgeS003G037082F03AtanP4 = N3.frac (30224600027952233163669610383560210486892589144637799665160002497759426218227637615681) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_e6aa33ad49c043f5
  have hBridge3 : q11EdgeS003G037082F03AtanDown = N3.frac (48422261673) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (48422261673 : Int) * (48422261673 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2344715425528484758929 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G037082F03AtanDown * q11EdgeS003G037082F03AtanDown) = N3.frac (2344715425528484758929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G037082F03AtanDown ^ 2) = (q11EdgeS003G037082F03AtanDown * q11EdgeS003G037082F03AtanDown) := pow_two q11EdgeS003G037082F03AtanDown
  have hBridge10 : (q11EdgeS003G037082F03AtanDown ^ 2) = N3.frac (2344715425528484758929) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (30224600027952233163669610383560210486892589144637799665160002497759426218227637615681 : Int) * (2344715425528484758929 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (70868085915968272721550467675102924989422987149541732601381042818598135433269186306374857790393345635165649 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G037082F03AtanP4 * (q11EdgeS003G037082F03AtanDown ^ 2)) = N3.frac (70868085915968272721550467675102924989422987149541732601381042818598135433269186306374857790393345635165649) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (70868085915968272721550467675102924989422987149541732601381042818598135433269186306374857790393345635165649 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (70868085915968272721550467675102924989422987149541732601381042818598135433269186306374857790393345635165649 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G037082F03AtanP4 * (q11EdgeS003G037082F03AtanDown ^ 2)) = q11EdgeS003G037082F03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G037082F03AtanDown ^ 2) 4 q11EdgeS003G037082F03AtanP4 q11EdgeS003G037082F03AtanP5 q11EdgeS003G037082F03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_9e800b08479b8ef7 : q11EdgeS003G037082F03AtanP6 = N3.frac (166165494224848766161886264234638842337702016227405259350220134826018365493082781591936063784805198983392004520522117396746829921) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS003G037082F03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G037082F03AtanP6_exact : (q11EdgeS003G037082F03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G037082F03AtanP6 := by
  have hBridge1 : q11EdgeS003G037082F03AtanP6 = N3.frac (166165494224848766161886264234638842337702016227405259350220134826018365493082781591936063784805198983392004520522117396746829921) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_9e800b08479b8ef7
  have hBridge2 : q11EdgeS003G037082F03AtanP5 = N3.frac (70868085915968272721550467675102924989422987149541732601381042818598135433269186306374857790393345635165649) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_67873611e630239d
  have hBridge3 : q11EdgeS003G037082F03AtanDown = N3.frac (48422261673) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (48422261673 : Int) * (48422261673 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2344715425528484758929 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G037082F03AtanDown * q11EdgeS003G037082F03AtanDown) = N3.frac (2344715425528484758929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G037082F03AtanDown ^ 2) = (q11EdgeS003G037082F03AtanDown * q11EdgeS003G037082F03AtanDown) := pow_two q11EdgeS003G037082F03AtanDown
  have hBridge10 : (q11EdgeS003G037082F03AtanDown ^ 2) = N3.frac (2344715425528484758929) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (70868085915968272721550467675102924989422987149541732601381042818598135433269186306374857790393345635165649 : Int) * (2344715425528484758929 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (166165494224848766161886264234638842337702016227405259350220134826018365493082781591936063784805198983392004520522117396746829921 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G037082F03AtanP5 * (q11EdgeS003G037082F03AtanDown ^ 2)) = N3.frac (166165494224848766161886264234638842337702016227405259350220134826018365493082781591936063784805198983392004520522117396746829921) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (166165494224848766161886264234638842337702016227405259350220134826018365493082781591936063784805198983392004520522117396746829921 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (166165494224848766161886264234638842337702016227405259350220134826018365493082781591936063784805198983392004520522117396746829921 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G037082F03AtanP5 * (q11EdgeS003G037082F03AtanDown ^ 2)) = q11EdgeS003G037082F03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G037082F03AtanDown ^ 2) 5 q11EdgeS003G037082F03AtanP5 q11EdgeS003G037082F03AtanP6 q11EdgeS003G037082F03AtanP5_exact hBridge19
def q11EdgeS003G037082F03AtanSeries : QI := ⟨((184233156603482979554210009754627909338448801088226939333103327218820634858010129074524627991155919341222965919655526205151025321607364353758858568483307383 : Rat) / (5005 * 2 ^ 507)), ((184233156605396444527695534785402225735117527884752115969780763032322284883193362302261455381385959304876237930522443688837697376566651746227440761608503433 : Rat) / (5005 * 2 ^ 507))⟩
def q11EdgeS003G037082F03AtanShifted : QI := ⟨((184233156603482979554210009754627909338448801088226939333103327218820634858010129074524627991155919341222965919655526205151025321607364353758858568483307383 : Rat) / (5005 * 2 ^ 507)), ((184233156605396444527695534785402225735117527884752115969780763032322284883193362302261455381385959304876237930522443688837697376566651746227440761608503433 : Rat) / (5005 * 2 ^ 507))⟩
def q11EdgeS003G037082F03AtanPositive : QI := ⟨((59315276682071406194085311954496362459932149782965123813138187219513891841904699229385932317571390313379627219099574550301348621367045967112744355261380084581715683952219 : Rat) / (95462799072265625 * 2 ^ 507)), ((59315276682107902642296425880925867579917634402742867004686683153340086512750801221764593724410255469512427564913425976995692041043954227685660517929474264517713111693733 : Rat) / (95462799072265625 * 2 ^ 507))⟩
def q11EdgeS003G037082F03AtanValue : QI := ⟨((407628395961 : Rat) / 274877906944), ((815256791923 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_61ff3b512aa5a54f : q11EdgeS003G037082F03AtanSeries.lo = N3.frac (184233156603482979554210009754627909338448801088226939333103327218820634858010129074524627991155919341222965919655526205151025321607364353758858568483307383) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G037082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_35001212702e255f : q11EdgeS003G037082F03AtanSeries.hi = N3.frac (184233156605396444527695534785402225735117527884752115969780763032322284883193362302261455381385959304876237930522443688837697376566651746227440761608503433) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G037082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G037082F03AtanSeries_exact : atser q11EdgeS003G037082F03AtanRatio = q11EdgeS003G037082F03AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G037082F03AtanRatio q11EdgeS003G037082F03AtanDown q11EdgeS003G037082F03AtanUp q11EdgeS003G037082F03AtanH0 q11EdgeS003G037082F03AtanP6 q11EdgeS003G037082F03AtanSeries
    q11EdgeS003G037082F03AtanDown_exact q11EdgeS003G037082F03AtanUp_exact q11EdgeS003G037082F03AtanH0_exact q11EdgeS003G037082F03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G037082F03AtanDown = N3.frac (48422261673) (549755813888) := rfl
  have hBridge5 : q11EdgeS003G037082F03AtanUp = N3.frac (96844523347) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G037082F03AtanH0 = N3.frac (968366392879252827474504720798691954937127662427204349426119438006062515191341436106586744506367530902684393682077963373) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_1bac8b1498f87c51
  have hBridge7 : q11EdgeS003G037082F03AtanP6 = N3.frac (166165494224848766161886264234638842337702016227405259350220134826018365493082781591936063784805198983392004520522117396746829921) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_9e800b08479b8ef7
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (48422261673 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 48422261673 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS003G037082F03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (48422261673 : Int) * (968366392879252827474504720798691954937127662427204349426119438006062515191341436106586744506367530902684393682077963373 : Int) * (((385 * 2 ^ 429 : Nat) : Int) : Int) = (46890490871338304304695591326588067398085519933056899321755282808081260470991672683040753661360523796080697609006927112834315703029 : Int) * 549755813888 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G037082F03AtanDown * q11EdgeS003G037082F03AtanH0) = N3.frac (46890490871338304304695591326588067398085519933056899321755282808081260470991672683040753661360523796080697609006927112834315703029) (((385 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (48422261673 : Int) * (166165494224848766161886264234638842337702016227405259350220134826018365493082781591936063784805198983392004520522117396746829921 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (8046109042378997253942044566034103094325998063263109742072789318698801622609808121695435587273456106504641224028720867169300557367887917833 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS003G037082F03AtanDown * q11EdgeS003G037082F03AtanP6) = N3.frac (8046109042378997253942044566034103094325998063263109742072789318698801622609808121695435587273456106504641224028720867169300557367887917833) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (8046109042378997253942044566034103094325998063263109742072789318698801622609808121695435587273456106504641224028720867169300557367887917833 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (8046109042378997253942044566034103094325998063263109742072789318698801622609808121695435587273456106504641224028720867169300557367887917833 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS003G037082F03AtanDown * q11EdgeS003G037082F03AtanP6) / (13 : Rat)) = N3.frac (8046109042378997253942044566034103094325998063263109742072789318698801622609808121695435587273456106504641224028720867169300557367887917833) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((46890490871338304304695591326588067398085519933056899321755282808081260470991672683040753661360523796080697609006927112834315703029 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (8046109042378997253942044566034103094325998063263109742072789318698801622609808121695435587273456106504641224028720867169300557367887917833 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (184233156603482979554210009754627909338448801088226939333103327218820634858010129074524627991155919341222965919655526205151025321607364353758858568483307383 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS003G037082F03AtanDown * q11EdgeS003G037082F03AtanH0) - ((q11EdgeS003G037082F03AtanDown * q11EdgeS003G037082F03AtanP6) / (13 : Rat))) = N3.frac (184233156603482979554210009754627909338448801088226939333103327218820634858010129074524627991155919341222965919655526205151025321607364353758858568483307383) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((46890490871338304304695591326588067398085519933056899321755282808081260470991672683040753661360523796080697609006927112834315703029 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (8046109042378997253942044566034103094325998063263109742072789318698801622609808121695435587273456106504641224028720867169300557367887917833 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (184233156603489175058172641582513444712764647347609570351612039813322030905785527151774037543409624826625166480857534778893527436675084715188031842180038793 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS003G037082F03AtanDown * q11EdgeS003G037082F03AtanH0) + ((q11EdgeS003G037082F03AtanDown * q11EdgeS003G037082F03AtanP6) / (13 : Rat))) = N3.frac (184233156603489175058172641582513444712764647347609570351612039813322030905785527151774037543409624826625166480857534778893527436675084715188031842180038793) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((96844523347 : Int) * 549755813888 - (48422261673 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS003G037082F03AtanUp - q11EdgeS003G037082F03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((184233156603489175058172641582513444712764647347609570351612039813322030905785527151774037543409624826625166480857534778893527436675084715188031842180038793 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 507 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (184233156605396444527695534785402225735117527884752115969780763032322284883193362302261455381385959304876237930522443688837697376566651746227440761608503433 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS003G037082F03AtanDown * q11EdgeS003G037082F03AtanH0) + ((q11EdgeS003G037082F03AtanDown * q11EdgeS003G037082F03AtanP6) / (13 : Rat))) + (q11EdgeS003G037082F03AtanUp - q11EdgeS003G037082F03AtanDown)) = N3.frac (184233156605396444527695534785402225735117527884752115969780763032322284883193362302261455381385959304876237930522443688837697376566651746227440761608503433) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS003G037082F03AtanSeries.lo = N3.frac (184233156603482979554210009754627909338448801088226939333103327218820634858010129074524627991155919341222965919655526205151025321607364353758858568483307383) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_61ff3b512aa5a54f
  have hBridge52 : q11EdgeS003G037082F03AtanSeries.hi = N3.frac (184233156605396444527695534785402225735117527884752115969780763032322284883193362302261455381385959304876237930522443688837697376566651746227440761608503433) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_35001212702e255f
  have hInt53 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (184233156603482979554210009754627909338448801088226939333103327218820634858010129074524627991155919341222965919655526205151025321607364353758858568483307383 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (184233156603482979554210009754627909338448801088226939333103327218820634858010129074524627991155919341222965919655526205151025321607364353758858568483307383 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS003G037082F03AtanDown * q11EdgeS003G037082F03AtanH0) - ((q11EdgeS003G037082F03AtanDown * q11EdgeS003G037082F03AtanP6) / (13 : Rat))) = q11EdgeS003G037082F03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (184233156605396444527695534785402225735117527884752115969780763032322284883193362302261455381385959304876237930522443688837697376566651746227440761608503433 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (184233156605396444527695534785402225735117527884752115969780763032322284883193362302261455381385959304876237930522443688837697376566651746227440761608503433 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS003G037082F03AtanDown * q11EdgeS003G037082F03AtanH0) + ((q11EdgeS003G037082F03AtanDown * q11EdgeS003G037082F03AtanP6) / (13 : Rat))) + (q11EdgeS003G037082F03AtanUp - q11EdgeS003G037082F03AtanDown)) = q11EdgeS003G037082F03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_85f66e9be7ad42be : q11EdgeS003G037082F03AtanShifted.lo = N3.frac (184233156603482979554210009754627909338448801088226939333103327218820634858010129074524627991155919341222965919655526205151025321607364353758858568483307383) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G037082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_0c1d2fb665d011ce : q11EdgeS003G037082F03AtanShifted.hi = N3.frac (184233156605396444527695534785402225735117527884752115969780763032322284883193362302261455381385959304876237930522443688837697376566651746227440761608503433) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G037082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G037082F03AtanShifted_exact : atanS q11EdgeS003G037082F03AtanReduced = q11EdgeS003G037082F03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G037082F03AtanReduced q11EdgeS003G037082F03AtanRatio q11EdgeS003G037082F03AtanIndex q11EdgeS003G037082F03AtanSeries q11EdgeS003G037082F03AtanShifted
    q11EdgeS003G037082F03AtanIndex_exact q11EdgeS003G037082F03AtanRatio_exact q11EdgeS003G037082F03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G037082F03AtanSeries.lo = N3.frac (184233156603482979554210009754627909338448801088226939333103327218820634858010129074524627991155919341222965919655526205151025321607364353758858568483307383) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_61ff3b512aa5a54f
  have hBridge5 : q11EdgeS003G037082F03AtanSeries.hi = N3.frac (184233156605396444527695534785402225735117527884752115969780763032322284883193362302261455381385959304876237930522443688837697376566651746227440761608503433) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_35001212702e255f
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) + (184233156603482979554210009754627909338448801088226939333103327218820634858010129074524627991155919341222965919655526205151025321607364353758858568483307383 : Int) * 1) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (184233156603482979554210009754627909338448801088226939333103327218820634858010129074524627991155919341222965919655526205151025321607364353758858568483307383 : Int) * 1 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS003G037082F03AtanSeries.lo) = N3.frac (184233156603482979554210009754627909338448801088226939333103327218820634858010129074524627991155919341222965919655526205151025321607364353758858568483307383) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) + (184233156605396444527695534785402225735117527884752115969780763032322284883193362302261455381385959304876237930522443688837697376566651746227440761608503433 : Int) * 1) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (184233156605396444527695534785402225735117527884752115969780763032322284883193362302261455381385959304876237930522443688837697376566651746227440761608503433 : Int) * 1 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS003G037082F03AtanSeries.hi) = N3.frac (184233156605396444527695534785402225735117527884752115969780763032322284883193362302261455381385959304876237930522443688837697376566651746227440761608503433) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS003G037082F03AtanShifted.lo = N3.frac (184233156603482979554210009754627909338448801088226939333103327218820634858010129074524627991155919341222965919655526205151025321607364353758858568483307383) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_85f66e9be7ad42be
  have hBridge17 : q11EdgeS003G037082F03AtanShifted.hi = N3.frac (184233156605396444527695534785402225735117527884752115969780763032322284883193362302261455381385959304876237930522443688837697376566651746227440761608503433) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_0c1d2fb665d011ce
  have hInt18 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (184233156603482979554210009754627909338448801088226939333103327218820634858010129074524627991155919341222965919655526205151025321607364353758858568483307383 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (184233156603482979554210009754627909338448801088226939333103327218820634858010129074524627991155919341222965919655526205151025321607364353758858568483307383 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS003G037082F03AtanSeries.lo) = q11EdgeS003G037082F03AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (184233156605396444527695534785402225735117527884752115969780763032322284883193362302261455381385959304876237930522443688837697376566651746227440761608503433 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (184233156605396444527695534785402225735117527884752115969780763032322284883193362302261455381385959304876237930522443688837697376566651746227440761608503433 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS003G037082F03AtanSeries.hi) = q11EdgeS003G037082F03AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS003G037082F03AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_59bdac78aea5f117 : q11EdgeS003G037082F03AtanPositive.lo = N3.frac (59315276682071406194085311954496362459932149782965123813138187219513891841904699229385932317571390313379627219099574550301348621367045967112744355261380084581715683952219) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G037082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8f6b10210fe09bff : q11EdgeS003G037082F03AtanPositive.hi = N3.frac (59315276682107902642296425880925867579917634402742867004686683153340086512750801221764593724410255469512427564913425976995692041043954227685660517929474264517713111693733) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G037082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G037082F03AtanPositive_exact : atanP q11EdgeS003G037082F03AtanMagnitude = q11EdgeS003G037082F03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G037082F03AtanMagnitude q11EdgeS003G037082F03AtanReduced q11EdgeS003G037082F03AtanShifted q11EdgeS003G037082F03AtanPositive
    q11EdgeS003G037082F03AtanReduced_exact q11EdgeS003G037082F03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G037082F03AtanMagnitude = N3.frac (30451036022028013839501) (2682114490150000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (2682114490150000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2682114490149999999999 rfl
  have hInt7 : (1 : Int) * 2682114490150000000000 < (30451036022028013839501 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27768921531878013839500 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G037082F03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G037082F03AtanShifted.lo = N3.frac (184233156603482979554210009754627909338448801088226939333103327218820634858010129074524627991155919341222965919655526205151025321607364353758858568483307383) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_85f66e9be7ad42be
  have hBridge24 : q11EdgeS003G037082F03AtanShifted.hi = N3.frac (184233156605396444527695534785402225735117527884752115969780763032322284883193362302261455381385959304876237930522443688837697376566651746227440761608503433) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_0c1d2fb665d011ce
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) - (184233156605396444527695534785402225735117527884752115969780763032322284883193362302261455381385959304876237930522443688837697376566651746227440761608503433 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) = (59315276682071406194085311954496362459932149782965123813138187219513891841904699229385932317571390313379627219099574550301348621367045967112744355261380084581715683952219 : Int) * 100000000000000000000 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G037082F03AtanShifted.hi) = N3.frac (59315276682071406194085311954496362459932149782965123813138187219513891841904699229385932317571390313379627219099574550301348621367045967112744355261380084581715683952219) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) - (184233156603482979554210009754627909338448801088226939333103327218820634858010129074524627991155919341222965919655526205151025321607364353758858568483307383 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) = (59315276682107902642296425880925867579917634402742867004686683153340086512750801221764593724410255469512427564913425976995692041043954227685660517929474264517713111693733 : Int) * 200000000000000000000 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G037082F03AtanShifted.lo) = N3.frac (59315276682107902642296425880925867579917634402742867004686683153340086512750801221764593724410255469512427564913425976995692041043954227685660517929474264517713111693733) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G037082F03AtanPositive.lo = N3.frac (59315276682071406194085311954496362459932149782965123813138187219513891841904699229385932317571390313379627219099574550301348621367045967112744355261380084581715683952219) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_59bdac78aea5f117
  have hBridge46 : q11EdgeS003G037082F03AtanPositive.hi = N3.frac (59315276682107902642296425880925867579917634402742867004686683153340086512750801221764593724410255469512427564913425976995692041043954227685660517929474264517713111693733) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_8f6b10210fe09bff
  have hInt47 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (59315276682071406194085311954496362459932149782965123813138187219513891841904699229385932317571390313379627219099574550301348621367045967112744355261380084581715683952219 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) = (59315276682071406194085311954496362459932149782965123813138187219513891841904699229385932317571390313379627219099574550301348621367045967112744355261380084581715683952219 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G037082F03AtanShifted.hi) = q11EdgeS003G037082F03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (59315276682107902642296425880925867579917634402742867004686683153340086512750801221764593724410255469512427564913425976995692041043954227685660517929474264517713111693733 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) = (59315276682107902642296425880925867579917634402742867004686683153340086512750801221764593724410255469512427564913425976995692041043954227685660517929474264517713111693733 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G037082F03AtanShifted.lo) = q11EdgeS003G037082F03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G037082F03AtanValue_exact : atanI q11EdgeS003G037082F03AtanArgument = q11EdgeS003G037082F03AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G037082F03AtanArgument q11EdgeS003G037082F03AtanMagnitude q11EdgeS003G037082F03AtanPositive q11EdgeS003G037082F03AtanValue
    q11EdgeS003G037082F03AtanMagnitude_exact q11EdgeS003G037082F03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G037082F03AtanArgument = N3.frac (30451036022028013839501) (2682114490150000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (2682114490150000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2682114490149999999999 rfl
  have hInt7 : (0 : Int) * 2682114490150000000000 ≤ (30451036022028013839501 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 30451036022028013839501 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G037082F03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G037082F03AtanPositive.lo = N3.frac (59315276682071406194085311954496362459932149782965123813138187219513891841904699229385932317571390313379627219099574550301348621367045967112744355261380084581715683952219) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_59bdac78aea5f117
  have hBridge10 : q11EdgeS003G037082F03AtanPositive.hi = N3.frac (59315276682107902642296425880925867579917634402742867004686683153340086512750801221764593724410255469512427564913425976995692041043954227685660517929474264517713111693733) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_8f6b10210fe09bff
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1630513583844 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) ≤ (59315276682071406194085311954496362459932149782965123813138187219513891841904699229385932317571390313379627219099574550301348621367045967112744355261380084581715683952219 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 20300683492318928495325904344509496879031774975554017453360696242866697626544529995108729981841596079969047128914286434470413915082318682229425171707571749133473697234944 rfl
  have hInt13 : (59315276682071406194085311954496362459932149782965123813138187219513891841904699229385932317571390313379627219099574550301348621367045967112744355261380084581715683952219 : Int) * 1099511627776 < ((1630513583844 : Int)+1) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 19697656333169816766920224641384384363263863306783724908367510049421265388605362942368728055490313848107583374158072343364381907701266259743009595345228250866526302765055 rfl
  have hBridge14 : (rdn q11EdgeS003G037082F03AtanPositive.lo) = N3.frac (1630513583844) 1099511627776 := root129_rdn_cert (1630513583844 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1630513583846 : Int)-1) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) < (59315276682107902642296425880925867579917634402742867004686683153340086512750801221764593724410255469512427564913425976995692041043954227685660517929474264517713111693733 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 20430612847474539775767657547981999420774996568404405337388972360432867436173386658982078304653383602895906278359399837147327673846546094632825405755143023354471207927807 rfl
  have hInt17 : (59315276682107902642296425880925867579917634402742867004686683153340086512750801221764593724410255469512427564913425976995692041043954227685660517929474264517713111693733 : Int) * 1099511627776 ≤ (1630513583846 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 19567726978014205486478471437911881821520641713933337024339233931855095578976506278495379732678526325180724224712958940687468148937038847339609361297656976645528792072192 rfl
  have hBridge18 : (rup q11EdgeS003G037082F03AtanPositive.hi) = N3.frac (1630513583846) 1099511627776 := root129_rup_cert (1630513583846 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G037082F03AtanValue.lo = N3.frac (407628395961) (274877906944) := rfl
  have hBridge20 : q11EdgeS003G037082F03AtanValue.hi = N3.frac (815256791923) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1630513583844 : Int) * 274877906944 = (407628395961 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G037082F03AtanPositive.lo) = q11EdgeS003G037082F03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1630513583846 : Int) * 549755813888 = (815256791923 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G037082F03AtanPositive.hi) = q11EdgeS003G037082F03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G037082F03 : EV := ⟨⟨((5635345435399 : Rat) / 1099511627776), ((5635345435407 : Rat) / 1099511627776)⟩, ⟨((3863964376769 : Rat) / 2199023255552), ((3863964376771 : Rat) / 2199023255552)⟩, ⟨((407628395961 : Rat) / 274877906944), ((815256791923 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS003G037082F03AtU_exact : edge q11EdgeS003G037082F03U q11EdgeS003G037082Y = q11EdgeS003G037082F03 := by
  refine q11Edge082_exact q11EdgeS003G037082F03U q11EdgeS003G037082Y q11EdgeS003G037082F03LogArgument q11EdgeS003G037082F03AtanArgument q11EdgeS003G037082F03LogValue q11EdgeS003G037082F03AtanValue q11EdgeS003G037082F03
    q11EdgeS003G037082F03LogArgument_exact q11EdgeS003G037082F03AtanArgument_exact q11EdgeS003G037082F03LogValue_exact q11EdgeS003G037082F03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G037082F03U = N3.frac (30451036022028013839501) (5274355490485406245000) := rfl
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
  have hInt18 : (0 : Int) * 5274355490485406245000 ≤ (30451036022028013839501 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 30451036022028013839501 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G037082F03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1054871098097081249 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1054871098097081248 rfl
  have hInt22 : (0 : Int) * 1054871098097081249 ≤ (536422898030000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 536422898030000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G037082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G037082F03LogValue.lo = N3.frac (3863964376769) (1099511627776) := rfl
  have hBridge25 : q11EdgeS003G037082F03LogValue.hi = N3.frac (3863964376771) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (3863964376769 : Int) * (2199023255552 : Int) = (3863964376769 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G037082F03LogValue.lo) = N3.frac (3863964376769) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (3863964376771 : Int) * (2199023255552 : Int) = (3863964376771 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G037082F03LogValue.hi) = N3.frac (3863964376771) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G037082F03AtanValue.lo = N3.frac (407628395961) (274877906944) := rfl
  have hBridge37 : q11EdgeS003G037082F03AtanValue.hi = N3.frac (815256791923) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((3863964376769 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1664941121217 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G037082F03LogValue.lo) - (1 : Rat)) = N3.frac (1664941121217) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5274355490485406245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (11598430381625783801625171722240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (30451036022028013839501 : Int) * (1664941121217 : Int) * (11598430381625783801625171722240000 : Int) = (50699182056734576872122388023792717 : Int) * 5274355490485406245000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS003G037082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G037082F03LogValue.lo) - (1 : Rat))) = N3.frac (50699182056734576872122388023792717) (11598430381625783801625171722240000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1054871098097081249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2265318433911285898754916352 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (536422898030000000 : Int) * (407628395961 : Int) * (2265318433911285898754916352 : Int) = (1708290667818124741068984375 : Int) * 1054871098097081249 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS003G037082Y * q11EdgeS003G037082F03AtanValue.lo) = N3.frac (1708290667818124741068984375) (2265318433911285898754916352) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (11598430381625783801625171722240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2265318433911285898754916352 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (11598430381625783801625171722240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((50699182056734576872122388023792717 : Int) * 2265318433911285898754916352 + (1708290667818124741068984375 : Int) * 11598430381625783801625171722240000) * (11598430381625783801625171722240000 : Int) = (59445630275963375546395588023792717 : Int) * 11598430381625783801625171722240000 * 2265318433911285898754916352 := rfl
  have hBridge57 : ((q11EdgeS003G037082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G037082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS003G037082Y * q11EdgeS003G037082F03AtanValue.lo)) = N3.frac (59445630275963375546395588023792717) (11598430381625783801625171722240000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((3863964376771 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1664941121219 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G037082F03LogValue.hi) - (1 : Rat)) = N3.frac (1664941121219) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5274355490485406245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (11598430381625783801625171722240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (30451036022028013839501 : Int) * (1664941121219 : Int) * (11598430381625783801625171722240000 : Int) = (50699182056795478944166444051471719 : Int) * 5274355490485406245000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS003G037082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G037082F03LogValue.hi) - (1 : Rat))) = N3.frac (50699182056795478944166444051471719) (11598430381625783801625171722240000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1054871098097081249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4530636867822571797509832704 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (536422898030000000 : Int) * (815256791923 : Int) * (4530636867822571797509832704 : Int) = (3416581335640440286028828125 : Int) * 1054871098097081249 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS003G037082Y * q11EdgeS003G037082F03AtanValue.hi) = N3.frac (3416581335640440286028828125) (4530636867822571797509832704) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (11598430381625783801625171722240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4530636867822571797509832704 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (11598430381625783801625171722240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((50699182056795478944166444051471719 : Int) * 4530636867822571797509832704 + (3416581335640440286028828125 : Int) * 11598430381625783801625171722240000) * (11598430381625783801625171722240000 : Int) = (59445630276035006076400244051471719 : Int) * 11598430381625783801625171722240000 * 4530636867822571797509832704 := rfl
  have hBridge77 : ((q11EdgeS003G037082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G037082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS003G037082Y * q11EdgeS003G037082F03AtanValue.hi)) = N3.frac (59445630276035006076400244051471719) (11598430381625783801625171722240000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (11598430381625783801625171722240000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (5635345435399 : Int) * 11598430381625783801625171722240000 ≤ (59445630275963375546395588023792717 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6816786522961614800305794309947392 rfl
  have hInt80 : (59445630275963375546395588023792717 : Int) * 1099511627776 < ((5635345435399 : Int)+1) * 11598430381625783801625171722240000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4781643858664169001319377412292607 rfl
  have hBridge81 : (rdn ((q11EdgeS003G037082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G037082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS003G037082Y * q11EdgeS003G037082F03AtanValue.lo))) = N3.frac (5635345435399) 1099511627776 := root129_rdn_cert (5635345435399 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (11598430381625783801625171722240000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((5635345435407 : Int)-1) * 11598430381625783801625171722240000 < (59445630276035006076400244051471719 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4386374495458086041239192489426943 rfl
  have hInt84 : (59445630276035006076400244051471719 : Int) * 1099511627776 ≤ (5635345435407 : Int) * 11598430381625783801625171722240000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7212055886167697760385979232813056 rfl
  have hBridge85 : (rup ((q11EdgeS003G037082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G037082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS003G037082Y * q11EdgeS003G037082F03AtanValue.hi))) = N3.frac (5635345435407) 1099511627776 := root129_rup_cert (5635345435407 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G037082F03.g.lo = N3.frac (5635345435399) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (5635345435399 : Int) * 1099511627776 = (5635345435399 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G037082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G037082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS003G037082Y * q11EdgeS003G037082F03AtanValue.lo))) = q11EdgeS003G037082F03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G037082F03.g.hi = N3.frac (5635345435407) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (5635345435407 : Int) * 1099511627776 = (5635345435407 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G037082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G037082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS003G037082Y * q11EdgeS003G037082F03AtanValue.hi))) = q11EdgeS003G037082F03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G037082F03.l.lo = N3.frac (3863964376769) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (3863964376769 : Int) * 2199023255552 = (3863964376769 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G037082F03LogValue.lo) = q11EdgeS003G037082F03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G037082F03.l.hi = N3.frac (3863964376771) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (3863964376771 : Int) * 2199023255552 = (3863964376771 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G037082F03LogValue.hi) = q11EdgeS003G037082F03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G037082F03.a.lo = N3.frac (407628395961) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (407628395961 : Int) * 274877906944 = (407628395961 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS003G037082F03AtanValue.lo = q11EdgeS003G037082F03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G037082F03.a.hi = N3.frac (815256791923) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (815256791923 : Int) * 549755813888 = (815256791923 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS003G037082F03AtanValue.hi = q11EdgeS003G037082F03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G037082F03_exact : edge (q11EdgeS003G037082X + frequencyEdge 3) q11EdgeS003G037082Y = q11EdgeS003G037082F03 := by
  rw [q11EdgeS003G037082F03U_exact]
  exact q11EdgeS003G037082F03AtU_exact

end Li2Lean.P0.Q11Data
end
