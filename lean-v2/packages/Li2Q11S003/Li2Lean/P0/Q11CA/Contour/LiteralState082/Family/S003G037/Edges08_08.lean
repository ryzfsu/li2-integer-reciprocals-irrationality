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
def q11EdgeS003G037082P08U : Rat := ((5397847442222334175751 : Rat) / 5274355490485406245000)
def q11EdgeS003G037082P08LogArgument : Rat := ((36330495147778789734765360043590876556414001 : Rat) / 27818825840013550286627689322685000025000000)
def q11EdgeS003G037082P08AtanArgument : Rat := ((5397847442222334175751 : Rat) / 2682114490150000000000)
theorem q11EdgeS003G037082P08U_exact : q11EdgeS003G037082X - pinnedEdge 8 = q11EdgeS003G037082P08U := by
  have hBridge1 : q11EdgeS003G037082X = N3.frac (11990791805329091982001) (5274355490485406245000) := rfl
  have hBridge2 : pinnedEdge 8 = N3.frac (40) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5274355490485406245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5274355490485406245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((11990791805329091982001 : Int) * 32 - (40 : Int) * 5274355490485406245000) * (5274355490485406245000 : Int) = (5397847442222334175751 : Int) * 5274355490485406245000 * 32 := rfl
  have hBridge7 : (q11EdgeS003G037082X - pinnedEdge 8) = N3.frac (5397847442222334175751) (5274355490485406245000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G037082P08U = N3.frac (5397847442222334175751) (5274355490485406245000) := rfl
  have hInt9 : (5274355490485406245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5274355490485406245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (5397847442222334175751 : Int) * 5274355490485406245000 = (5397847442222334175751 : Int) * 5274355490485406245000 := rfl
  have hBridge12 : (q11EdgeS003G037082X - pinnedEdge 8) = q11EdgeS003G037082P08U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G037082P08LogArgument_exact : q11EdgeS003G037082P08U ^ 2 + q11EdgeS003G037082Y ^ 2 = q11EdgeS003G037082P08LogArgument := by
  have hBridge1 : q11EdgeS003G037082P08U = N3.frac (5397847442222334175751) (5274355490485406245000) := rfl
  have hInt2 : (5274355490485406245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5274355490485406245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (27818825840013550286627689322685000025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5397847442222334175751 : Int) * (5397847442222334175751 : Int) * (27818825840013550286627689322685000025000000 : Int) = (29136757009506195287742860043590876556414001 : Int) * 5274355490485406245000 * 5274355490485406245000 := rfl
  have hBridge6 : (q11EdgeS003G037082P08U * q11EdgeS003G037082P08U) = N3.frac (29136757009506195287742860043590876556414001) (27818825840013550286627689322685000025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G037082P08U ^ 2) = (q11EdgeS003G037082P08U * q11EdgeS003G037082P08U) := pow_two q11EdgeS003G037082P08U
  have hBridge8 : (q11EdgeS003G037082P08U ^ 2) = N3.frac (29136757009506195287742860043590876556414001) (27818825840013550286627689322685000025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((29136757009506195287742860043590876556414001 : Int) * 1112753033600542011465107572907400001 + (287749525530903777880900000000000000 : Int) * 27818825840013550286627689322685000025000000) * (27818825840013550286627689322685000025000000 : Int) = (36330495147778789734765360043590876556414001 : Int) * 27818825840013550286627689322685000025000000 * 1112753033600542011465107572907400001 := rfl
  have hBridge21 : ((q11EdgeS003G037082P08U ^ 2) + (q11EdgeS003G037082Y ^ 2)) = N3.frac (36330495147778789734765360043590876556414001) (27818825840013550286627689322685000025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G037082P08LogArgument = N3.frac (36330495147778789734765360043590876556414001) (27818825840013550286627689322685000025000000) := rfl
  have hInt23 : (27818825840013550286627689322685000025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (27818825840013550286627689322685000025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (36330495147778789734765360043590876556414001 : Int) * 27818825840013550286627689322685000025000000 = (36330495147778789734765360043590876556414001 : Int) * 27818825840013550286627689322685000025000000 := rfl
  have hBridge26 : ((q11EdgeS003G037082P08U ^ 2) + (q11EdgeS003G037082Y ^ 2)) = q11EdgeS003G037082P08LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G037082P08AtanArgument_exact : q11EdgeS003G037082P08U / q11EdgeS003G037082Y = q11EdgeS003G037082P08AtanArgument := by
  have hBridge1 : q11EdgeS003G037082P08U = N3.frac (5397847442222334175751) (5274355490485406245000) := rfl
  have hBridge2 : q11EdgeS003G037082Y = N3.frac (536422898030000000) (1054871098097081249) := rfl
  have hInt3 : (5274355490485406245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1054871098097081249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2682114490150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (536422898030000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (5397847442222334175751 : Int) * 1054871098097081249 * (2682114490150000000000 : Int) = (5397847442222334175751 : Int) * 5274355490485406245000 * (536422898030000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G037082P08U / q11EdgeS003G037082Y) = N3.frac (5397847442222334175751) (2682114490150000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G037082P08AtanArgument = N3.frac (5397847442222334175751) (2682114490150000000000) := rfl
  have hInt10 : (2682114490150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2682114490150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5397847442222334175751 : Int) * 2682114490150000000000 = (5397847442222334175751 : Int) * 2682114490150000000000 := rfl
  have hBridge13 : (q11EdgeS003G037082P08U / q11EdgeS003G037082Y) = q11EdgeS003G037082P08AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G037082P08LogK : Int := 0
def q11EdgeS003G037082P08LogDown : Rat := ((717963477099 : Rat) / 549755813888)
def q11EdgeS003G037082P08LogUp : Rat := ((1435926954199 : Rat) / 1099511627776)
def q11EdgeS003G037082P08LogY : Rat := ((168207663211 : Rat) / 1267719290987)
theorem q11EdgeS003G037082P08LogK_exact : logRed q11EdgeS003G037082P08LogArgument = q11EdgeS003G037082P08LogK := by
  have hBridge1 : q11EdgeS003G037082P08LogArgument = N3.frac (36330495147778789734765360043590876556414001) (27818825840013550286627689322685000025000000) := rfl
  have hInt2 : (27818825840013550286627689322685000025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-10052900161734937465686598778630612435413999 : Int) * 36330495147778789734765360043590876556414001 + (13128765485913759817141649952936456656287251 : Int) * 27818825840013550286627689322685000025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G037082P08LogArgument.num = (36330495147778789734765360043590876556414001 : Int) ∧ q11EdgeS003G037082P08LogArgument.den = (27818825840013550286627689322685000025000000 : Nat) := N3.canonical hInt2 (-10052900161734937465686598778630612435413999) (13128765485913759817141649952936456656287251) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 144 ≤ 36330495147778789734765360043590876556414001 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (36330495147778789734765360043590876556414001 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 36330495147778789734765360043590876556414001 = 144 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 27818825840013550286627689322685000025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (27818825840013550286627689322685000025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 27818825840013550286627689322685000025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt13 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (27818825840013550286627689322685000025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (27818825840013550286627689322685000025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (36330495147778789734765360043590876556414001 : Int) * 1 * (27818825840013550286627689322685000025000000 : Int) = (36330495147778789734765360043590876556414001 : Int) * 27818825840013550286627689322685000025000000 * (1 : Int) := rfl
  have hBridge22 : (q11EdgeS003G037082P08LogArgument / pow2z (0 : Int)) = N3.frac (36330495147778789734765360043590876556414001) (27818825840013550286627689322685000025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (27818825840013550286627689322685000025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27818825840013550286627689322685000024999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (36330495147778789734765360043590876556414001 : Int) * 3 ≤ (4 : Int) * 27818825840013550286627689322685000025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2283817916717831942214677159967370430757997 rfl
  have hBridge42 : (q11EdgeS003G037082P08LogArgument / pow2z (0 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (27818825840013550286627689322685000025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27818825840013550286627689322685000024999999 rfl
  have hInt45 : (2 : Int) * 27818825840013550286627689322685000025000000 ≤ (36330495147778789734765360043590876556414001 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 53353833763309268631040701485402629619242003 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G037082P08LogArgument / pow2z (0 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (144 : Int) - 144 = 0 := rfl
  have he : (Nat.log2 q11EdgeS003G037082P08LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G037082P08LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 36330495147778789734765360043590876556414001 : Int) - (Nat.log2 27818825840013550286627689322685000025000000 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G037082P08LogArgument (0) he hBridge42 hBridge46
theorem q11EdgeS003G037082P08LogDown_exact : rdn (q11EdgeS003G037082P08LogArgument / pow2z q11EdgeS003G037082P08LogK) = q11EdgeS003G037082P08LogDown := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt3 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G037082P08LogK = pow2z (0 : Int) := by simp only [q11EdgeS003G037082P08LogK]
  have hBridge8 : pow2z q11EdgeS003G037082P08LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G037082P08LogArgument = N3.frac (36330495147778789734765360043590876556414001) (27818825840013550286627689322685000025000000) := rfl
  have hInt10 : (27818825840013550286627689322685000025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (27818825840013550286627689322685000025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (36330495147778789734765360043590876556414001 : Int) * 1 * (27818825840013550286627689322685000025000000 : Int) = (36330495147778789734765360043590876556414001 : Int) * 27818825840013550286627689322685000025000000 * (1 : Int) := rfl
  have hBridge15 : (q11EdgeS003G037082P08LogArgument / pow2z q11EdgeS003G037082P08LogK) = N3.frac (36330495147778789734765360043590876556414001) (27818825840013550286627689322685000025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (27818825840013550286627689322685000025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1435926954198 : Int) * 27818825840013550286627689322685000025000000 ≤ (36330495147778789734765360043590876556414001 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 27050673913292501013637325445631877916891776 rfl
  have hInt18 : (36330495147778789734765360043590876556414001 : Int) * 1099511627776 < ((1435926954198 : Int)+1) * 27818825840013550286627689322685000025000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 768151926721049272990363877053122108108223 rfl
  have hBridge19 : (rdn (q11EdgeS003G037082P08LogArgument / pow2z q11EdgeS003G037082P08LogK)) = N3.frac (1435926954198) 1099511627776 := root129_rdn_cert (1435926954198 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G037082P08LogDown = N3.frac (717963477099) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1435926954198 : Int) * 549755813888 = (717963477099 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G037082P08LogArgument / pow2z q11EdgeS003G037082P08LogK)) = q11EdgeS003G037082P08LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G037082P08LogUp_exact : rup (q11EdgeS003G037082P08LogArgument / pow2z q11EdgeS003G037082P08LogK) = q11EdgeS003G037082P08LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt3 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G037082P08LogK = pow2z (0 : Int) := by simp only [q11EdgeS003G037082P08LogK]
  have hBridge8 : pow2z q11EdgeS003G037082P08LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G037082P08LogArgument = N3.frac (36330495147778789734765360043590876556414001) (27818825840013550286627689322685000025000000) := rfl
  have hInt10 : (27818825840013550286627689322685000025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (27818825840013550286627689322685000025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (36330495147778789734765360043590876556414001 : Int) * 1 * (27818825840013550286627689322685000025000000 : Int) = (36330495147778789734765360043590876556414001 : Int) * 27818825840013550286627689322685000025000000 * (1 : Int) := rfl
  have hBridge15 : (q11EdgeS003G037082P08LogArgument / pow2z q11EdgeS003G037082P08LogK) = N3.frac (36330495147778789734765360043590876556414001) (27818825840013550286627689322685000025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (27818825840013550286627689322685000025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1435926954199 : Int)-1) * 27818825840013550286627689322685000025000000 < (36330495147778789734765360043590876556414001 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27050673913292501013637325445631877916891775 rfl
  have hInt18 : (36330495147778789734765360043590876556414001 : Int) * 1099511627776 ≤ (1435926954199 : Int) * 27818825840013550286627689322685000025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 768151926721049272990363877053122108108224 rfl
  have hBridge19 : (rup (q11EdgeS003G037082P08LogArgument / pow2z q11EdgeS003G037082P08LogK)) = N3.frac (1435926954199) 1099511627776 := root129_rup_cert (1435926954199 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G037082P08LogUp = N3.frac (1435926954199) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1435926954199 : Int) * 1099511627776 = (1435926954199 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G037082P08LogArgument / pow2z q11EdgeS003G037082P08LogK)) = q11EdgeS003G037082P08LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G037082P08LogY_exact : logCoordinate q11EdgeS003G037082P08LogDown = q11EdgeS003G037082P08LogY := by
  have hBridge1 : q11EdgeS003G037082P08LogDown = N3.frac (717963477099) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((717963477099 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (168207663211 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS003G037082P08LogDown - (1 : Rat)) = N3.frac (168207663211) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((717963477099 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1267719290987 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS003G037082P08LogDown + (1 : Rat)) = N3.frac (1267719290987) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1267719290987 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1267719290987 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (168207663211 : Int) * 549755813888 * (1267719290987 : Int) = (168207663211 : Int) * 549755813888 * (1267719290987 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G037082P08LogDown - (1 : Rat)) / (q11EdgeS003G037082P08LogDown + (1 : Rat))) = N3.frac (168207663211) (1267719290987) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G037082P08LogDown = ((q11EdgeS003G037082P08LogDown - (1 : Rat)) / (q11EdgeS003G037082P08LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G037082P08LogDown = N3.frac (168207663211) (1267719290987) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G037082P08LogY = N3.frac (168207663211) (1267719290987) := rfl
  have hInt23 : (1267719290987 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1267719290987 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (168207663211 : Int) * 1267719290987 = (168207663211 : Int) * 1267719290987 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G037082P08LogDown = q11EdgeS003G037082P08LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G037082P08LogH0 : Rat := ((5338318545288914051258295873152491291108017813018795055274183364497118604364938931311813187948454921509666634205576592205076 : Rat) / 5306842391514463711418095491733360239271184515351680694319504850905577641716208319749169616466231318197219534799239740615255)
def q11EdgeS003G037082P08LogH1 : Rat := ((1112474598363407844875817399724525924016020030511222550832029070360484710982199841454996761023243301 : Rat) / 3302098253668281063655871192680863386700750858057787482001967380890420857740748581826978495596586895)
def q11EdgeS003G037082P08LogH2 : Rat := ((416175027683388360528482506448039015608202100343380649612120074623013306016 : Rat) / 2054678106573158665829225178433275786989606879831442416617142188428423160455)
def q11EdgeS003G037082P08LogH3 : Rat := ((259249880163790550592359317889097147171513089964095 : Rat) / 1789887070658081011648923642217858717558897471348773)
def q11EdgeS003G037082P08LogH4 : Rat := ((17932878569812548599250548 : Rat) / 159104107873317615963982731)
def q11EdgeS003G037082P08LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G037082P08LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G037082P08LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G037082P08LogP1 : Rat := ((28293817962905202830521 : Rat) / 1607112200740581979434169)
def q11EdgeS003G037082P08LogP2 : Rat := ((800540134918017121655716015400787230249131441 : Rat) / 2582809625769236669046065861786231915669404720561)
def q11EdgeS003G037082P08LogP3 : Rat := ((22650336849369947430199489303321357707362849129337928774394975510761 : Rat) / 4150864861763956900665101370572274317150720969356449326499277148340248809)
def q11EdgeS003G037082P08LogP4 : Rat := ((640864507614557056011877837322830244751865275670335140559128977338225530350663334894736481 : Rat) / 6670905562966224371021962005415885629698486581934924206064580567455395672203532488539350496154721)
def q11EdgeS003G037082P08LogP5 : Rat := ((18132503717333152570335853243760012929778275884169585643342917506993792400695448237904403269811120534185598936601 : Rat) / 10720893720231239821046657559057293412669059626973092311756575456374904326699410746968019427204507713529736433937858061849)
def q11EdgeS003G037082P08LogP6 : Rat := ((513037759389926116622017557077113379145774049973779707068998707944798957757264960339946634028105322158730008210716982728128912826799121 : Rat) / 17229679100626713030162103762296613410766046284732367600248043279334326650919404165784965017039576783117663272662596926135476282051602716025918481)
theorem q11EdgeS003G037082P08LogH6_exact : hsum (q11EdgeS003G037082P08LogY ^ 2) 6 0 = q11EdgeS003G037082P08LogH6 := by
  have hBridge1 : q11EdgeS003G037082P08LogY = N3.frac (168207663211) (1267719290987) := rfl
  have hInt2 : (1267719290987 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1267719290987 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1607112200740581979434169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (168207663211 : Int) * (168207663211 : Int) * (1607112200740581979434169 : Int) = (28293817962905202830521 : Int) * 1267719290987 * 1267719290987 := rfl
  have hBridge6 : (q11EdgeS003G037082P08LogY * q11EdgeS003G037082P08LogY) = N3.frac (28293817962905202830521) (1607112200740581979434169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G037082P08LogY ^ 2) = (q11EdgeS003G037082P08LogY * q11EdgeS003G037082P08LogY) := pow_two q11EdgeS003G037082P08LogY
  have hBridge8 : (q11EdgeS003G037082P08LogY ^ 2) = N3.frac (28293817962905202830521) (1607112200740581979434169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G037082P08LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G037082P08LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G037082P08LogH5_exact : hsum (q11EdgeS003G037082P08LogY ^ 2) 5 1 = q11EdgeS003G037082P08LogH5 := by
  have hBridge1 : q11EdgeS003G037082P08LogY = N3.frac (168207663211) (1267719290987) := rfl
  have hInt2 : (1267719290987 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1267719290987 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1607112200740581979434169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (168207663211 : Int) * (168207663211 : Int) * (1607112200740581979434169 : Int) = (28293817962905202830521 : Int) * 1267719290987 * 1267719290987 := rfl
  have hBridge6 : (q11EdgeS003G037082P08LogY * q11EdgeS003G037082P08LogY) = N3.frac (28293817962905202830521) (1607112200740581979434169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G037082P08LogY ^ 2) = (q11EdgeS003G037082P08LogY * q11EdgeS003G037082P08LogY) := pow_two q11EdgeS003G037082P08LogY
  have hBridge8 : (q11EdgeS003G037082P08LogY ^ 2) = N3.frac (28293817962905202830521) (1607112200740581979434169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G037082P08LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G037082P08LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1607112200740581979434169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (28293817962905202830521 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1607112200740581979434169 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G037082P08LogY ^ 2) * q11EdgeS003G037082P08LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G037082P08LogY ^ 2) * q11EdgeS003G037082P08LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G037082P08LogY ^ 2) * q11EdgeS003G037082P08LogH6)) = q11EdgeS003G037082P08LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G037082P08LogY ^ 2) 5 0 q11EdgeS003G037082P08LogH6 q11EdgeS003G037082P08LogH5 q11EdgeS003G037082P08LogH6_exact hBridge32
theorem q11EdgeS003G037082P08LogH4_exact : hsum (q11EdgeS003G037082P08LogY ^ 2) 4 2 = q11EdgeS003G037082P08LogH4 := by
  have hBridge1 : q11EdgeS003G037082P08LogY = N3.frac (168207663211) (1267719290987) := rfl
  have hInt2 : (1267719290987 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1267719290987 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1607112200740581979434169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (168207663211 : Int) * (168207663211 : Int) * (1607112200740581979434169 : Int) = (28293817962905202830521 : Int) * 1267719290987 * 1267719290987 := rfl
  have hBridge6 : (q11EdgeS003G037082P08LogY * q11EdgeS003G037082P08LogY) = N3.frac (28293817962905202830521) (1607112200740581979434169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G037082P08LogY ^ 2) = (q11EdgeS003G037082P08LogY * q11EdgeS003G037082P08LogY) := pow_two q11EdgeS003G037082P08LogY
  have hBridge8 : (q11EdgeS003G037082P08LogY ^ 2) = N3.frac (28293817962905202830521) (1607112200740581979434169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G037082P08LogH4 = N3.frac (17932878569812548599250548) (159104107873317615963982731) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G037082P08LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1607112200740581979434169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (17678234208146401773775859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (28293817962905202830521 : Int) * (1 : Int) * (17678234208146401773775859 : Int) = (28293817962905202830521 : Int) * 1607112200740581979434169 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G037082P08LogY ^ 2) * q11EdgeS003G037082P08LogH5) = N3.frac (28293817962905202830521) (17678234208146401773775859) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (17678234208146401773775859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (159104107873317615963982731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 17678234208146401773775859 + (28293817962905202830521 : Int) * 9) * (159104107873317615963982731 : Int) = (17932878569812548599250548 : Int) * 9 * 17678234208146401773775859 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G037082P08LogY ^ 2) * q11EdgeS003G037082P08LogH5)) = N3.frac (17932878569812548599250548) (159104107873317615963982731) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (159104107873317615963982731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (159104107873317615963982731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (17932878569812548599250548 : Int) * 159104107873317615963982731 = (17932878569812548599250548 : Int) * 159104107873317615963982731 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G037082P08LogY ^ 2) * q11EdgeS003G037082P08LogH5)) = q11EdgeS003G037082P08LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G037082P08LogY ^ 2) 4 1 q11EdgeS003G037082P08LogH5 q11EdgeS003G037082P08LogH4 q11EdgeS003G037082P08LogH5_exact hBridge32
theorem q11EdgeS003G037082P08LogH3_exact : hsum (q11EdgeS003G037082P08LogY ^ 2) 3 3 = q11EdgeS003G037082P08LogH3 := by
  have hBridge1 : q11EdgeS003G037082P08LogY = N3.frac (168207663211) (1267719290987) := rfl
  have hInt2 : (1267719290987 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1267719290987 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1607112200740581979434169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (168207663211 : Int) * (168207663211 : Int) * (1607112200740581979434169 : Int) = (28293817962905202830521 : Int) * 1267719290987 * 1267719290987 := rfl
  have hBridge6 : (q11EdgeS003G037082P08LogY * q11EdgeS003G037082P08LogY) = N3.frac (28293817962905202830521) (1607112200740581979434169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G037082P08LogY ^ 2) = (q11EdgeS003G037082P08LogY * q11EdgeS003G037082P08LogY) := pow_two q11EdgeS003G037082P08LogY
  have hBridge8 : (q11EdgeS003G037082P08LogY ^ 2) = N3.frac (28293817962905202830521) (1607112200740581979434169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G037082P08LogH3 = N3.frac (259249880163790550592359317889097147171513089964095) (1789887070658081011648923642217858717558897471348773) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G037082P08LogH4 = N3.frac (17932878569812548599250548) (159104107873317615963982731) := rfl
  have hInt19 : (1607112200740581979434169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (159104107873317615963982731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (255698152951154430235560520316836959651271067335539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (28293817962905202830521 : Int) * (17932878569812548599250548 : Int) * (255698152951154430235560520316836959651271067335539 : Int) = (507389601805160050971256796037169645748860375508 : Int) * 1607112200740581979434169 * 159104107873317615963982731 := rfl
  have hBridge23 : ((q11EdgeS003G037082P08LogY ^ 2) * q11EdgeS003G037082P08LogH4) = N3.frac (507389601805160050971256796037169645748860375508) (255698152951154430235560520316836959651271067335539) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (255698152951154430235560520316836959651271067335539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1789887070658081011648923642217858717558897471348773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 255698152951154430235560520316836959651271067335539 + (507389601805160050971256796037169645748860375508 : Int) * 7) * (1789887070658081011648923642217858717558897471348773 : Int) = (259249880163790550592359317889097147171513089964095 : Int) * 7 * 255698152951154430235560520316836959651271067335539 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G037082P08LogY ^ 2) * q11EdgeS003G037082P08LogH4)) = N3.frac (259249880163790550592359317889097147171513089964095) (1789887070658081011648923642217858717558897471348773) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1789887070658081011648923642217858717558897471348773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1789887070658081011648923642217858717558897471348773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (259249880163790550592359317889097147171513089964095 : Int) * 1789887070658081011648923642217858717558897471348773 = (259249880163790550592359317889097147171513089964095 : Int) * 1789887070658081011648923642217858717558897471348773 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G037082P08LogY ^ 2) * q11EdgeS003G037082P08LogH4)) = q11EdgeS003G037082P08LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G037082P08LogY ^ 2) 3 2 q11EdgeS003G037082P08LogH4 q11EdgeS003G037082P08LogH3 q11EdgeS003G037082P08LogH4_exact hBridge32
theorem q11EdgeS003G037082P08LogH2_exact : hsum (q11EdgeS003G037082P08LogY ^ 2) 2 4 = q11EdgeS003G037082P08LogH2 := by
  have hBridge1 : q11EdgeS003G037082P08LogY = N3.frac (168207663211) (1267719290987) := rfl
  have hInt2 : (1267719290987 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1267719290987 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1607112200740581979434169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (168207663211 : Int) * (168207663211 : Int) * (1607112200740581979434169 : Int) = (28293817962905202830521 : Int) * 1267719290987 * 1267719290987 := rfl
  have hBridge6 : (q11EdgeS003G037082P08LogY * q11EdgeS003G037082P08LogY) = N3.frac (28293817962905202830521) (1607112200740581979434169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G037082P08LogY ^ 2) = (q11EdgeS003G037082P08LogY * q11EdgeS003G037082P08LogY) := pow_two q11EdgeS003G037082P08LogY
  have hBridge8 : (q11EdgeS003G037082P08LogY ^ 2) = N3.frac (28293817962905202830521) (1607112200740581979434169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G037082P08LogH2 = N3.frac (416175027683388360528482506448039015608202100343380649612120074623013306016) (2054678106573158665829225178433275786989606879831442416617142188428423160455) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G037082P08LogH3 = N3.frac (259249880163790550592359317889097147171513089964095) (1789887070658081011648923642217858717558897471348773) := rfl
  have hInt19 : (1607112200740581979434169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1789887070658081011648923642217858717558897471348773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (410935621314631733165845035686655157397921375966288483323428437685684632091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (28293817962905202830521 : Int) * (259249880163790550592359317889097147171513089964095 : Int) * (410935621314631733165845035686655157397921375966288483323428437685684632091 : Int) = (1047881273751325472527494152276771642056144875418433257738327387465734785 : Int) * 1607112200740581979434169 * 1789887070658081011648923642217858717558897471348773 := rfl
  have hBridge23 : ((q11EdgeS003G037082P08LogY ^ 2) * q11EdgeS003G037082P08LogH3) = N3.frac (1047881273751325472527494152276771642056144875418433257738327387465734785) (410935621314631733165845035686655157397921375966288483323428437685684632091) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (410935621314631733165845035686655157397921375966288483323428437685684632091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2054678106573158665829225178433275786989606879831442416617142188428423160455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 410935621314631733165845035686655157397921375966288483323428437685684632091 + (1047881273751325472527494152276771642056144875418433257738327387465734785 : Int) * 5) * (2054678106573158665829225178433275786989606879831442416617142188428423160455 : Int) = (416175027683388360528482506448039015608202100343380649612120074623013306016 : Int) * 5 * 410935621314631733165845035686655157397921375966288483323428437685684632091 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G037082P08LogY ^ 2) * q11EdgeS003G037082P08LogH3)) = N3.frac (416175027683388360528482506448039015608202100343380649612120074623013306016) (2054678106573158665829225178433275786989606879831442416617142188428423160455) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2054678106573158665829225178433275786989606879831442416617142188428423160455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2054678106573158665829225178433275786989606879831442416617142188428423160455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (416175027683388360528482506448039015608202100343380649612120074623013306016 : Int) * 2054678106573158665829225178433275786989606879831442416617142188428423160455 = (416175027683388360528482506448039015608202100343380649612120074623013306016 : Int) * 2054678106573158665829225178433275786989606879831442416617142188428423160455 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G037082P08LogY ^ 2) * q11EdgeS003G037082P08LogH3)) = q11EdgeS003G037082P08LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G037082P08LogY ^ 2) 2 3 q11EdgeS003G037082P08LogH3 q11EdgeS003G037082P08LogH2 q11EdgeS003G037082P08LogH3_exact hBridge32
theorem q11EdgeS003G037082P08LogH1_exact : hsum (q11EdgeS003G037082P08LogY ^ 2) 1 5 = q11EdgeS003G037082P08LogH1 := by
  have hBridge1 : q11EdgeS003G037082P08LogY = N3.frac (168207663211) (1267719290987) := rfl
  have hInt2 : (1267719290987 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1267719290987 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1607112200740581979434169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (168207663211 : Int) * (168207663211 : Int) * (1607112200740581979434169 : Int) = (28293817962905202830521 : Int) * 1267719290987 * 1267719290987 := rfl
  have hBridge6 : (q11EdgeS003G037082P08LogY * q11EdgeS003G037082P08LogY) = N3.frac (28293817962905202830521) (1607112200740581979434169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G037082P08LogY ^ 2) = (q11EdgeS003G037082P08LogY * q11EdgeS003G037082P08LogY) := pow_two q11EdgeS003G037082P08LogY
  have hBridge8 : (q11EdgeS003G037082P08LogY ^ 2) = N3.frac (28293817962905202830521) (1607112200740581979434169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G037082P08LogH1 = N3.frac (1112474598363407844875817399724525924016020030511222550832029070360484710982199841454996761023243301) (3302098253668281063655871192680863386700750858057787482001967380890420857740748581826978495596586895) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G037082P08LogH2 = N3.frac (416175027683388360528482506448039015608202100343380649612120074623013306016) (2054678106573158665829225178433275786989606879831442416617142188428423160455) := rfl
  have hInt19 : (1607112200740581979434169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2054678106573158665829225178433275786989606879831442416617142188428423160455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3302098253668281063655871192680863386700750858057787482001967380890420857740748581826978495596586895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (28293817962905202830521 : Int) * (416175027683388360528482506448039015608202100343380649612120074623013306016 : Int) * (3302098253668281063655871192680863386700750858057787482001967380890420857740748581826978495596586895 : Int) = (11775180473980823657193668830904795115769744491960056831373276730344425068616980846003929157714336 : Int) * 1607112200740581979434169 * 2054678106573158665829225178433275786989606879831442416617142188428423160455 := rfl
  have hBridge23 : ((q11EdgeS003G037082P08LogY ^ 2) * q11EdgeS003G037082P08LogH2) = N3.frac (11775180473980823657193668830904795115769744491960056831373276730344425068616980846003929157714336) (3302098253668281063655871192680863386700750858057787482001967380890420857740748581826978495596586895) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3302098253668281063655871192680863386700750858057787482001967380890420857740748581826978495596586895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3302098253668281063655871192680863386700750858057787482001967380890420857740748581826978495596586895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3302098253668281063655871192680863386700750858057787482001967380890420857740748581826978495596586895 + (11775180473980823657193668830904795115769744491960056831373276730344425068616980846003929157714336 : Int) * 3) * (3302098253668281063655871192680863386700750858057787482001967380890420857740748581826978495596586895 : Int) = (1112474598363407844875817399724525924016020030511222550832029070360484710982199841454996761023243301 : Int) * 3 * 3302098253668281063655871192680863386700750858057787482001967380890420857740748581826978495596586895 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G037082P08LogY ^ 2) * q11EdgeS003G037082P08LogH2)) = N3.frac (1112474598363407844875817399724525924016020030511222550832029070360484710982199841454996761023243301) (3302098253668281063655871192680863386700750858057787482001967380890420857740748581826978495596586895) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3302098253668281063655871192680863386700750858057787482001967380890420857740748581826978495596586895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3302098253668281063655871192680863386700750858057787482001967380890420857740748581826978495596586895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1112474598363407844875817399724525924016020030511222550832029070360484710982199841454996761023243301 : Int) * 3302098253668281063655871192680863386700750858057787482001967380890420857740748581826978495596586895 = (1112474598363407844875817399724525924016020030511222550832029070360484710982199841454996761023243301 : Int) * 3302098253668281063655871192680863386700750858057787482001967380890420857740748581826978495596586895 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G037082P08LogY ^ 2) * q11EdgeS003G037082P08LogH2)) = q11EdgeS003G037082P08LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G037082P08LogY ^ 2) 1 4 q11EdgeS003G037082P08LogH2 q11EdgeS003G037082P08LogH1 q11EdgeS003G037082P08LogH2_exact hBridge32
theorem q11EdgeS003G037082P08LogH0_exact : hsum (q11EdgeS003G037082P08LogY ^ 2) 0 6 = q11EdgeS003G037082P08LogH0 := by
  have hBridge1 : q11EdgeS003G037082P08LogY = N3.frac (168207663211) (1267719290987) := rfl
  have hInt2 : (1267719290987 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1267719290987 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1607112200740581979434169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (168207663211 : Int) * (168207663211 : Int) * (1607112200740581979434169 : Int) = (28293817962905202830521 : Int) * 1267719290987 * 1267719290987 := rfl
  have hBridge6 : (q11EdgeS003G037082P08LogY * q11EdgeS003G037082P08LogY) = N3.frac (28293817962905202830521) (1607112200740581979434169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G037082P08LogY ^ 2) = (q11EdgeS003G037082P08LogY * q11EdgeS003G037082P08LogY) := pow_two q11EdgeS003G037082P08LogY
  have hBridge8 : (q11EdgeS003G037082P08LogY ^ 2) = N3.frac (28293817962905202830521) (1607112200740581979434169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G037082P08LogH0 = N3.frac (5338318545288914051258295873152491291108017813018795055274183364497118604364938931311813187948454921509666634205576592205076) (5306842391514463711418095491733360239271184515351680694319504850905577641716208319749169616466231318197219534799239740615255) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G037082P08LogH1 = N3.frac (1112474598363407844875817399724525924016020030511222550832029070360484710982199841454996761023243301) (3302098253668281063655871192680863386700750858057787482001967380890420857740748581826978495596586895) := rfl
  have hInt19 : (1607112200740581979434169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3302098253668281063655871192680863386700750858057787482001967380890420857740748581826978495596586895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5306842391514463711418095491733360239271184515351680694319504850905577641716208319749169616466231318197219534799239740615255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (28293817962905202830521 : Int) * (1112474598363407844875817399724525924016020030511222550832029070360484710982199841454996761023243301 : Int) * (5306842391514463711418095491733360239271184515351680694319504850905577641716208319749169616466231318197219534799239740615255 : Int) = (31476153774450339840200381419131051836833297667114360954678513591540962648730611562643571482223603312447099406336851589821 : Int) * 1607112200740581979434169 * 3302098253668281063655871192680863386700750858057787482001967380890420857740748581826978495596586895 := rfl
  have hBridge23 : ((q11EdgeS003G037082P08LogY ^ 2) * q11EdgeS003G037082P08LogH1) = N3.frac (31476153774450339840200381419131051836833297667114360954678513591540962648730611562643571482223603312447099406336851589821) (5306842391514463711418095491733360239271184515351680694319504850905577641716208319749169616466231318197219534799239740615255) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5306842391514463711418095491733360239271184515351680694319504850905577641716208319749169616466231318197219534799239740615255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5306842391514463711418095491733360239271184515351680694319504850905577641716208319749169616466231318197219534799239740615255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 5306842391514463711418095491733360239271184515351680694319504850905577641716208319749169616466231318197219534799239740615255 + (31476153774450339840200381419131051836833297667114360954678513591540962648730611562643571482223603312447099406336851589821 : Int) * 1) * (5306842391514463711418095491733360239271184515351680694319504850905577641716208319749169616466231318197219534799239740615255 : Int) = (5338318545288914051258295873152491291108017813018795055274183364497118604364938931311813187948454921509666634205576592205076 : Int) * 1 * 5306842391514463711418095491733360239271184515351680694319504850905577641716208319749169616466231318197219534799239740615255 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G037082P08LogY ^ 2) * q11EdgeS003G037082P08LogH1)) = N3.frac (5338318545288914051258295873152491291108017813018795055274183364497118604364938931311813187948454921509666634205576592205076) (5306842391514463711418095491733360239271184515351680694319504850905577641716208319749169616466231318197219534799239740615255) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5306842391514463711418095491733360239271184515351680694319504850905577641716208319749169616466231318197219534799239740615255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5306842391514463711418095491733360239271184515351680694319504850905577641716208319749169616466231318197219534799239740615255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5338318545288914051258295873152491291108017813018795055274183364497118604364938931311813187948454921509666634205576592205076 : Int) * 5306842391514463711418095491733360239271184515351680694319504850905577641716208319749169616466231318197219534799239740615255 = (5338318545288914051258295873152491291108017813018795055274183364497118604364938931311813187948454921509666634205576592205076 : Int) * 5306842391514463711418095491733360239271184515351680694319504850905577641716208319749169616466231318197219534799239740615255 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G037082P08LogY ^ 2) * q11EdgeS003G037082P08LogH1)) = q11EdgeS003G037082P08LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G037082P08LogY ^ 2) 0 5 q11EdgeS003G037082P08LogH1 q11EdgeS003G037082P08LogH0 q11EdgeS003G037082P08LogH1_exact hBridge32
theorem q11EdgeS003G037082P08LogP0_exact : (q11EdgeS003G037082P08LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G037082P08LogP0 := by
  have hBridge1 : q11EdgeS003G037082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G037082P08LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G037082P08LogP1_exact : (q11EdgeS003G037082P08LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G037082P08LogP1 := by
  have hBridge1 : q11EdgeS003G037082P08LogP1 = N3.frac (28293817962905202830521) (1607112200740581979434169) := rfl
  have hBridge2 : q11EdgeS003G037082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G037082P08LogY = N3.frac (168207663211) (1267719290987) := rfl
  have hInt4 : (1267719290987 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1267719290987 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1607112200740581979434169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (168207663211 : Int) * (168207663211 : Int) * (1607112200740581979434169 : Int) = (28293817962905202830521 : Int) * 1267719290987 * 1267719290987 := rfl
  have hBridge8 : (q11EdgeS003G037082P08LogY * q11EdgeS003G037082P08LogY) = N3.frac (28293817962905202830521) (1607112200740581979434169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G037082P08LogY ^ 2) = (q11EdgeS003G037082P08LogY * q11EdgeS003G037082P08LogY) := pow_two q11EdgeS003G037082P08LogY
  have hBridge10 : (q11EdgeS003G037082P08LogY ^ 2) = N3.frac (28293817962905202830521) (1607112200740581979434169) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1607112200740581979434169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1607112200740581979434169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (28293817962905202830521 : Int) * (1607112200740581979434169 : Int) = (28293817962905202830521 : Int) * 1 * 1607112200740581979434169 := rfl
  have hBridge15 : (q11EdgeS003G037082P08LogP0 * (q11EdgeS003G037082P08LogY ^ 2)) = N3.frac (28293817962905202830521) (1607112200740581979434169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1607112200740581979434169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1607112200740581979434169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (28293817962905202830521 : Int) * 1607112200740581979434169 = (28293817962905202830521 : Int) * 1607112200740581979434169 := rfl
  have hBridge19 : (q11EdgeS003G037082P08LogP0 * (q11EdgeS003G037082P08LogY ^ 2)) = q11EdgeS003G037082P08LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G037082P08LogY ^ 2) 0 q11EdgeS003G037082P08LogP0 q11EdgeS003G037082P08LogP1 q11EdgeS003G037082P08LogP0_exact hBridge19
theorem q11EdgeS003G037082P08LogP2_exact : (q11EdgeS003G037082P08LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G037082P08LogP2 := by
  have hBridge1 : q11EdgeS003G037082P08LogP2 = N3.frac (800540134918017121655716015400787230249131441) (2582809625769236669046065861786231915669404720561) := rfl
  have hBridge2 : q11EdgeS003G037082P08LogP1 = N3.frac (28293817962905202830521) (1607112200740581979434169) := rfl
  have hBridge3 : q11EdgeS003G037082P08LogY = N3.frac (168207663211) (1267719290987) := rfl
  have hInt4 : (1267719290987 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1267719290987 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1607112200740581979434169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (168207663211 : Int) * (168207663211 : Int) * (1607112200740581979434169 : Int) = (28293817962905202830521 : Int) * 1267719290987 * 1267719290987 := rfl
  have hBridge8 : (q11EdgeS003G037082P08LogY * q11EdgeS003G037082P08LogY) = N3.frac (28293817962905202830521) (1607112200740581979434169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G037082P08LogY ^ 2) = (q11EdgeS003G037082P08LogY * q11EdgeS003G037082P08LogY) := pow_two q11EdgeS003G037082P08LogY
  have hBridge10 : (q11EdgeS003G037082P08LogY ^ 2) = N3.frac (28293817962905202830521) (1607112200740581979434169) := hBridge9.trans hBridge8
  have hInt11 : (1607112200740581979434169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1607112200740581979434169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2582809625769236669046065861786231915669404720561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (28293817962905202830521 : Int) * (28293817962905202830521 : Int) * (2582809625769236669046065861786231915669404720561 : Int) = (800540134918017121655716015400787230249131441 : Int) * 1607112200740581979434169 * 1607112200740581979434169 := rfl
  have hBridge15 : (q11EdgeS003G037082P08LogP1 * (q11EdgeS003G037082P08LogY ^ 2)) = N3.frac (800540134918017121655716015400787230249131441) (2582809625769236669046065861786231915669404720561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2582809625769236669046065861786231915669404720561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2582809625769236669046065861786231915669404720561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (800540134918017121655716015400787230249131441 : Int) * 2582809625769236669046065861786231915669404720561 = (800540134918017121655716015400787230249131441 : Int) * 2582809625769236669046065861786231915669404720561 := rfl
  have hBridge19 : (q11EdgeS003G037082P08LogP1 * (q11EdgeS003G037082P08LogY ^ 2)) = q11EdgeS003G037082P08LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G037082P08LogY ^ 2) 1 q11EdgeS003G037082P08LogP1 q11EdgeS003G037082P08LogP2 q11EdgeS003G037082P08LogP1_exact hBridge19
theorem q11EdgeS003G037082P08LogP3_exact : (q11EdgeS003G037082P08LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G037082P08LogP3 := by
  have hBridge1 : q11EdgeS003G037082P08LogP3 = N3.frac (22650336849369947430199489303321357707362849129337928774394975510761) (4150864861763956900665101370572274317150720969356449326499277148340248809) := rfl
  have hBridge2 : q11EdgeS003G037082P08LogP2 = N3.frac (800540134918017121655716015400787230249131441) (2582809625769236669046065861786231915669404720561) := rfl
  have hBridge3 : q11EdgeS003G037082P08LogY = N3.frac (168207663211) (1267719290987) := rfl
  have hInt4 : (1267719290987 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1267719290987 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1607112200740581979434169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (168207663211 : Int) * (168207663211 : Int) * (1607112200740581979434169 : Int) = (28293817962905202830521 : Int) * 1267719290987 * 1267719290987 := rfl
  have hBridge8 : (q11EdgeS003G037082P08LogY * q11EdgeS003G037082P08LogY) = N3.frac (28293817962905202830521) (1607112200740581979434169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G037082P08LogY ^ 2) = (q11EdgeS003G037082P08LogY * q11EdgeS003G037082P08LogY) := pow_two q11EdgeS003G037082P08LogY
  have hBridge10 : (q11EdgeS003G037082P08LogY ^ 2) = N3.frac (28293817962905202830521) (1607112200740581979434169) := hBridge9.trans hBridge8
  have hInt11 : (2582809625769236669046065861786231915669404720561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1607112200740581979434169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4150864861763956900665101370572274317150720969356449326499277148340248809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (800540134918017121655716015400787230249131441 : Int) * (28293817962905202830521 : Int) * (4150864861763956900665101370572274317150720969356449326499277148340248809 : Int) = (22650336849369947430199489303321357707362849129337928774394975510761 : Int) * 2582809625769236669046065861786231915669404720561 * 1607112200740581979434169 := rfl
  have hBridge15 : (q11EdgeS003G037082P08LogP2 * (q11EdgeS003G037082P08LogY ^ 2)) = N3.frac (22650336849369947430199489303321357707362849129337928774394975510761) (4150864861763956900665101370572274317150720969356449326499277148340248809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4150864861763956900665101370572274317150720969356449326499277148340248809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4150864861763956900665101370572274317150720969356449326499277148340248809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (22650336849369947430199489303321357707362849129337928774394975510761 : Int) * 4150864861763956900665101370572274317150720969356449326499277148340248809 = (22650336849369947430199489303321357707362849129337928774394975510761 : Int) * 4150864861763956900665101370572274317150720969356449326499277148340248809 := rfl
  have hBridge19 : (q11EdgeS003G037082P08LogP2 * (q11EdgeS003G037082P08LogY ^ 2)) = q11EdgeS003G037082P08LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G037082P08LogY ^ 2) 2 q11EdgeS003G037082P08LogP2 q11EdgeS003G037082P08LogP3 q11EdgeS003G037082P08LogP2_exact hBridge19
theorem q11EdgeS003G037082P08LogP4_exact : (q11EdgeS003G037082P08LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G037082P08LogP4 := by
  have hBridge1 : q11EdgeS003G037082P08LogP4 = N3.frac (640864507614557056011877837322830244751865275670335140559128977338225530350663334894736481) (6670905562966224371021962005415885629698486581934924206064580567455395672203532488539350496154721) := rfl
  have hBridge2 : q11EdgeS003G037082P08LogP3 = N3.frac (22650336849369947430199489303321357707362849129337928774394975510761) (4150864861763956900665101370572274317150720969356449326499277148340248809) := rfl
  have hBridge3 : q11EdgeS003G037082P08LogY = N3.frac (168207663211) (1267719290987) := rfl
  have hInt4 : (1267719290987 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1267719290987 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1607112200740581979434169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (168207663211 : Int) * (168207663211 : Int) * (1607112200740581979434169 : Int) = (28293817962905202830521 : Int) * 1267719290987 * 1267719290987 := rfl
  have hBridge8 : (q11EdgeS003G037082P08LogY * q11EdgeS003G037082P08LogY) = N3.frac (28293817962905202830521) (1607112200740581979434169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G037082P08LogY ^ 2) = (q11EdgeS003G037082P08LogY * q11EdgeS003G037082P08LogY) := pow_two q11EdgeS003G037082P08LogY
  have hBridge10 : (q11EdgeS003G037082P08LogY ^ 2) = N3.frac (28293817962905202830521) (1607112200740581979434169) := hBridge9.trans hBridge8
  have hInt11 : (4150864861763956900665101370572274317150720969356449326499277148340248809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1607112200740581979434169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6670905562966224371021962005415885629698486581934924206064580567455395672203532488539350496154721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (22650336849369947430199489303321357707362849129337928774394975510761 : Int) * (28293817962905202830521 : Int) * (6670905562966224371021962005415885629698486581934924206064580567455395672203532488539350496154721 : Int) = (640864507614557056011877837322830244751865275670335140559128977338225530350663334894736481 : Int) * 4150864861763956900665101370572274317150720969356449326499277148340248809 * 1607112200740581979434169 := rfl
  have hBridge15 : (q11EdgeS003G037082P08LogP3 * (q11EdgeS003G037082P08LogY ^ 2)) = N3.frac (640864507614557056011877837322830244751865275670335140559128977338225530350663334894736481) (6670905562966224371021962005415885629698486581934924206064580567455395672203532488539350496154721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6670905562966224371021962005415885629698486581934924206064580567455395672203532488539350496154721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (6670905562966224371021962005415885629698486581934924206064580567455395672203532488539350496154721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (640864507614557056011877837322830244751865275670335140559128977338225530350663334894736481 : Int) * 6670905562966224371021962005415885629698486581934924206064580567455395672203532488539350496154721 = (640864507614557056011877837322830244751865275670335140559128977338225530350663334894736481 : Int) * 6670905562966224371021962005415885629698486581934924206064580567455395672203532488539350496154721 := rfl
  have hBridge19 : (q11EdgeS003G037082P08LogP3 * (q11EdgeS003G037082P08LogY ^ 2)) = q11EdgeS003G037082P08LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G037082P08LogY ^ 2) 3 q11EdgeS003G037082P08LogP3 q11EdgeS003G037082P08LogP4 q11EdgeS003G037082P08LogP3_exact hBridge19
theorem q11EdgeS003G037082P08LogP5_exact : (q11EdgeS003G037082P08LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G037082P08LogP5 := by
  have hBridge1 : q11EdgeS003G037082P08LogP5 = N3.frac (18132503717333152570335853243760012929778275884169585643342917506993792400695448237904403269811120534185598936601) (10720893720231239821046657559057293412669059626973092311756575456374904326699410746968019427204507713529736433937858061849) := rfl
  have hBridge2 : q11EdgeS003G037082P08LogP4 = N3.frac (640864507614557056011877837322830244751865275670335140559128977338225530350663334894736481) (6670905562966224371021962005415885629698486581934924206064580567455395672203532488539350496154721) := rfl
  have hBridge3 : q11EdgeS003G037082P08LogY = N3.frac (168207663211) (1267719290987) := rfl
  have hInt4 : (1267719290987 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1267719290987 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1607112200740581979434169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (168207663211 : Int) * (168207663211 : Int) * (1607112200740581979434169 : Int) = (28293817962905202830521 : Int) * 1267719290987 * 1267719290987 := rfl
  have hBridge8 : (q11EdgeS003G037082P08LogY * q11EdgeS003G037082P08LogY) = N3.frac (28293817962905202830521) (1607112200740581979434169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G037082P08LogY ^ 2) = (q11EdgeS003G037082P08LogY * q11EdgeS003G037082P08LogY) := pow_two q11EdgeS003G037082P08LogY
  have hBridge10 : (q11EdgeS003G037082P08LogY ^ 2) = N3.frac (28293817962905202830521) (1607112200740581979434169) := hBridge9.trans hBridge8
  have hInt11 : (6670905562966224371021962005415885629698486581934924206064580567455395672203532488539350496154721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1607112200740581979434169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (10720893720231239821046657559057293412669059626973092311756575456374904326699410746968019427204507713529736433937858061849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (640864507614557056011877837322830244751865275670335140559128977338225530350663334894736481 : Int) * (28293817962905202830521 : Int) * (10720893720231239821046657559057293412669059626973092311756575456374904326699410746968019427204507713529736433937858061849 : Int) = (18132503717333152570335853243760012929778275884169585643342917506993792400695448237904403269811120534185598936601 : Int) * 6670905562966224371021962005415885629698486581934924206064580567455395672203532488539350496154721 * 1607112200740581979434169 := rfl
  have hBridge15 : (q11EdgeS003G037082P08LogP4 * (q11EdgeS003G037082P08LogY ^ 2)) = N3.frac (18132503717333152570335853243760012929778275884169585643342917506993792400695448237904403269811120534185598936601) (10720893720231239821046657559057293412669059626973092311756575456374904326699410746968019427204507713529736433937858061849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (10720893720231239821046657559057293412669059626973092311756575456374904326699410746968019427204507713529736433937858061849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (10720893720231239821046657559057293412669059626973092311756575456374904326699410746968019427204507713529736433937858061849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (18132503717333152570335853243760012929778275884169585643342917506993792400695448237904403269811120534185598936601 : Int) * 10720893720231239821046657559057293412669059626973092311756575456374904326699410746968019427204507713529736433937858061849 = (18132503717333152570335853243760012929778275884169585643342917506993792400695448237904403269811120534185598936601 : Int) * 10720893720231239821046657559057293412669059626973092311756575456374904326699410746968019427204507713529736433937858061849 := rfl
  have hBridge19 : (q11EdgeS003G037082P08LogP4 * (q11EdgeS003G037082P08LogY ^ 2)) = q11EdgeS003G037082P08LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G037082P08LogY ^ 2) 4 q11EdgeS003G037082P08LogP4 q11EdgeS003G037082P08LogP5 q11EdgeS003G037082P08LogP4_exact hBridge19
theorem q11EdgeS003G037082P08LogP6_exact : (q11EdgeS003G037082P08LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G037082P08LogP6 := by
  have hBridge1 : q11EdgeS003G037082P08LogP6 = N3.frac (513037759389926116622017557077113379145774049973779707068998707944798957757264960339946634028105322158730008210716982728128912826799121) (17229679100626713030162103762296613410766046284732367600248043279334326650919404165784965017039576783117663272662596926135476282051602716025918481) := rfl
  have hBridge2 : q11EdgeS003G037082P08LogP5 = N3.frac (18132503717333152570335853243760012929778275884169585643342917506993792400695448237904403269811120534185598936601) (10720893720231239821046657559057293412669059626973092311756575456374904326699410746968019427204507713529736433937858061849) := rfl
  have hBridge3 : q11EdgeS003G037082P08LogY = N3.frac (168207663211) (1267719290987) := rfl
  have hInt4 : (1267719290987 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1267719290987 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1607112200740581979434169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (168207663211 : Int) * (168207663211 : Int) * (1607112200740581979434169 : Int) = (28293817962905202830521 : Int) * 1267719290987 * 1267719290987 := rfl
  have hBridge8 : (q11EdgeS003G037082P08LogY * q11EdgeS003G037082P08LogY) = N3.frac (28293817962905202830521) (1607112200740581979434169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G037082P08LogY ^ 2) = (q11EdgeS003G037082P08LogY * q11EdgeS003G037082P08LogY) := pow_two q11EdgeS003G037082P08LogY
  have hBridge10 : (q11EdgeS003G037082P08LogY ^ 2) = N3.frac (28293817962905202830521) (1607112200740581979434169) := hBridge9.trans hBridge8
  have hInt11 : (10720893720231239821046657559057293412669059626973092311756575456374904326699410746968019427204507713529736433937858061849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1607112200740581979434169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (17229679100626713030162103762296613410766046284732367600248043279334326650919404165784965017039576783117663272662596926135476282051602716025918481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (18132503717333152570335853243760012929778275884169585643342917506993792400695448237904403269811120534185598936601 : Int) * (28293817962905202830521 : Int) * (17229679100626713030162103762296613410766046284732367600248043279334326650919404165784965017039576783117663272662596926135476282051602716025918481 : Int) = (513037759389926116622017557077113379145774049973779707068998707944798957757264960339946634028105322158730008210716982728128912826799121 : Int) * 10720893720231239821046657559057293412669059626973092311756575456374904326699410746968019427204507713529736433937858061849 * 1607112200740581979434169 := rfl
  have hBridge15 : (q11EdgeS003G037082P08LogP5 * (q11EdgeS003G037082P08LogY ^ 2)) = N3.frac (513037759389926116622017557077113379145774049973779707068998707944798957757264960339946634028105322158730008210716982728128912826799121) (17229679100626713030162103762296613410766046284732367600248043279334326650919404165784965017039576783117663272662596926135476282051602716025918481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (17229679100626713030162103762296613410766046284732367600248043279334326650919404165784965017039576783117663272662596926135476282051602716025918481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (17229679100626713030162103762296613410766046284732367600248043279334326650919404165784965017039576783117663272662596926135476282051602716025918481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (513037759389926116622017557077113379145774049973779707068998707944798957757264960339946634028105322158730008210716982728128912826799121 : Int) * 17229679100626713030162103762296613410766046284732367600248043279334326650919404165784965017039576783117663272662596926135476282051602716025918481 = (513037759389926116622017557077113379145774049973779707068998707944798957757264960339946634028105322158730008210716982728128912826799121 : Int) * 17229679100626713030162103762296613410766046284732367600248043279334326650919404165784965017039576783117663272662596926135476282051602716025918481 := rfl
  have hBridge19 : (q11EdgeS003G037082P08LogP5 * (q11EdgeS003G037082P08LogY ^ 2)) = q11EdgeS003G037082P08LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G037082P08LogY ^ 2) 5 q11EdgeS003G037082P08LogP5 q11EdgeS003G037082P08LogP6 q11EdgeS003G037082P08LogP5_exact hBridge19
def q11EdgeS003G037082P08LogPositive : QI := ⟨((293508576557 : Rat) / 1099511627776), ((293508576577 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G037082P08LogPositive_exact : logPos q11EdgeS003G037082P08LogArgument q11EdgeS003G037082P08LogK = q11EdgeS003G037082P08LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G037082P08LogArgument q11EdgeS003G037082P08LogK q11EdgeS003G037082P08LogDown q11EdgeS003G037082P08LogUp q11EdgeS003G037082P08LogY q11EdgeS003G037082P08LogH0 q11EdgeS003G037082P08LogP6 q11EdgeS003G037082P08LogPositive
    q11EdgeS003G037082P08LogDown_exact q11EdgeS003G037082P08LogUp_exact q11EdgeS003G037082P08LogY_exact q11EdgeS003G037082P08LogH0_exact q11EdgeS003G037082P08LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G037082P08LogDown = N3.frac (717963477099) (549755813888) := rfl
  have hBridge5 : q11EdgeS003G037082P08LogUp = N3.frac (1435926954199) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G037082P08LogY = N3.frac (168207663211) (1267719290987) := rfl
  have hBridge7 : q11EdgeS003G037082P08LogH0 = N3.frac (5338318545288914051258295873152491291108017813018795055274183364497118604364938931311813187948454921509666634205576592205076) (5306842391514463711418095491733360239271184515351680694319504850905577641716208319749169616466231318197219534799239740615255) := rfl
  have hBridge8 : q11EdgeS003G037082P08LogP6 = N3.frac (513037759389926116622017557077113379145774049973779707068998707944798957757264960339946634028105322158730008210716982728128912826799121) (17229679100626713030162103762296613410766046284732367600248043279334326650919404165784965017039576783117663272662596926135476282051602716025918481) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (717963477099 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 717963477098 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G037082P08LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (1267719290987 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1267719290986 rfl
  have hInt15 : (0 : Int) * 1267719290987 ≤ (168207663211 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 168207663211 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS003G037082P08LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (1267719290987 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5306842391514463711418095491733360239271184515351680694319504850905577641716208319749169616466231318197219534799239740615255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6727586473950471401394488593102076562183922707421285866761538568034926032840151124978407895868573487132913539690478177359404855756206685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (168207663211 : Int) * (5338318545288914051258295873152491291108017813018795055274183364497118604364938931311813187948454921509666634205576592205076 : Int) * (6727586473950471401394488593102076562183922707421285866761538568034926032840151124978407895868573487132913539690478177359404855756206685 : Int) = (897946087978993105425981023001025431940308019314054249870591964638390180582940002294679735144181949465113444887335559959696511652659036 : Int) * 1267719290987 * 5306842391514463711418095491733360239271184515351680694319504850905577641716208319749169616466231318197219534799239740615255 := rfl
  have hBridge21 : (q11EdgeS003G037082P08LogY * q11EdgeS003G037082P08LogH0) = N3.frac (897946087978993105425981023001025431940308019314054249870591964638390180582940002294679735144181949465113444887335559959696511652659036) (6727586473950471401394488593102076562183922707421285866761538568034926032840151124978407895868573487132913539690478177359404855756206685) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (6727586473950471401394488593102076562183922707421285866761538568034926032840151124978407895868573487132913539690478177359404855756206685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6727586473950471401394488593102076562183922707421285866761538568034926032840151124978407895868573487132913539690478177359404855756206685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (897946087978993105425981023001025431940308019314054249870591964638390180582940002294679735144181949465113444887335559959696511652659036 : Int) * (6727586473950471401394488593102076562183922707421285866761538568034926032840151124978407895868573487132913539690478177359404855756206685 : Int) = (1795892175957986210851962046002050863880616038628108499741183929276780361165880004589359470288363898930226889774671119919393023305318072 : Int) * 1 * 6727586473950471401394488593102076562183922707421285866761538568034926032840151124978407895868573487132913539690478177359404855756206685 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS003G037082P08LogY * q11EdgeS003G037082P08LogH0)) = N3.frac (1795892175957986210851962046002050863880616038628108499741183929276780361165880004589359470288363898930226889774671119919393023305318072) (6727586473950471401394488593102076562183922707421285866761538568034926032840151124978407895868573487132913539690478177359404855756206685) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (1267719290987 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (17229679100626713030162103762296613410766046284732367600248043279334326650919404165784965017039576783117663272662596926135476282051602716025918481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (21842396573380028469949416527214987935887567988614142577236300071411802971234605300729410055706010653212470355416037434874631602190012628907380879048780030747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (168207663211 : Int) * (513037759389926116622017557077113379145774049973779707068998707944798957757264960339946634028105322158730008210716982728128912826799121 : Int) * (21842396573380028469949416527214987935887567988614142577236300071411802971234605300729410055706010653212470355416037434874631602190012628907380879048780030747 : Int) = (86296882645986745050929438228156056835414512271893020347368370604972893065537840337353015486312612338112312704587546951571212144961804520318837531 : Int) * 1267719290987 * 17229679100626713030162103762296613410766046284732367600248043279334326650919404165784965017039576783117663272662596926135476282051602716025918481 := rfl
  have hBridge31 : (q11EdgeS003G037082P08LogY * q11EdgeS003G037082P08LogP6) = N3.frac (86296882645986745050929438228156056835414512271893020347368370604972893065537840337353015486312612338112312704587546951571212144961804520318837531) (21842396573380028469949416527214987935887567988614142577236300071411802971234605300729410055706010653212470355416037434874631602190012628907380879048780030747) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (1267719290987 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1267719290987 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1607112200740581979434169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (168207663211 : Int) * (168207663211 : Int) * (1607112200740581979434169 : Int) = (28293817962905202830521 : Int) * 1267719290987 * 1267719290987 := rfl
  have hBridge36 : (q11EdgeS003G037082P08LogY * q11EdgeS003G037082P08LogY) = N3.frac (28293817962905202830521) (1607112200740581979434169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS003G037082P08LogY ^ 2) = (q11EdgeS003G037082P08LogY * q11EdgeS003G037082P08LogY) := pow_two q11EdgeS003G037082P08LogY
  have hBridge38 : (q11EdgeS003G037082P08LogY ^ 2) = N3.frac (28293817962905202830521) (1607112200740581979434169) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1607112200740581979434169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1607112200740581979434169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 1607112200740581979434169 - (28293817962905202830521 : Int) * 1) * (1607112200740581979434169 : Int) = (1578818382777676776603648 : Int) * 1 * 1607112200740581979434169 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS003G037082P08LogY ^ 2)) = N3.frac (1578818382777676776603648) (1607112200740581979434169) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (21842396573380028469949416527214987935887567988614142577236300071411802971234605300729410055706010653212470355416037434874631602190012628907380879048780030747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1607112200740581979434169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (21457852922827184180749542883278381479815600455307419772262014834227115321103623090724516402402259688820739984642197717533197386105562741776092018480747905024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1578818382777676776603648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (86296882645986745050929438228156056835414512271893020347368370604972893065537840337353015486312612338112312704587546951571212144961804520318837531 : Int) * 1607112200740581979434169 * (21457852922827184180749542883278381479815600455307419772262014834227115321103623090724516402402259688820739984642197717533197386105562741776092018480747905024 : Int) = (86296882645986745050929438228156056835414512271893020347368370604972893065537840337353015486312612338112312704587546951571212144961804520318837531 : Int) * 21842396573380028469949416527214987935887567988614142577236300071411802971234605300729410055706010653212470355416037434874631602190012628907380879048780030747 * (1578818382777676776603648 : Int) := rfl
  have hBridge49 : ((q11EdgeS003G037082P08LogY * q11EdgeS003G037082P08LogP6) / ((1 : Rat) - (q11EdgeS003G037082P08LogY ^ 2))) = N3.frac (86296882645986745050929438228156056835414512271893020347368370604972893065537840337353015486312612338112312704587546951571212144961804520318837531) (21457852922827184180749542883278381479815600455307419772262014834227115321103623090724516402402259688820739984642197717533197386105562741776092018480747905024) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (21457852922827184180749542883278381479815600455307419772262014834227115321103623090724516402402259688820739984642197717533197386105562741776092018480747905024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (10728926461413592090374771441639190739907800227653709886131007417113557660551811545362258201201129844410369992321098858766598693052781370888046009240373952512 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (86296882645986745050929438228156056835414512271893020347368370604972893065537840337353015486312612338112312704587546951571212144961804520318837531 : Int) * (10728926461413592090374771441639190739907800227653709886131007417113557660551811545362258201201129844410369992321098858766598693052781370888046009240373952512 : Int) = (86296882645986745050929438228156056835414512271893020347368370604972893065537840337353015486312612338112312704587546951571212144961804520318837531 : Int) * 1 * 21457852922827184180749542883278381479815600455307419772262014834227115321103623090724516402402259688820739984642197717533197386105562741776092018480747905024 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS003G037082P08LogY * q11EdgeS003G037082P08LogP6) / ((1 : Rat) - (q11EdgeS003G037082P08LogY ^ 2)))) = N3.frac (86296882645986745050929438228156056835414512271893020347368370604972893065537840337353015486312612338112312704587546951571212144961804520318837531) (10728926461413592090374771441639190739907800227653709886131007417113557660551811545362258201201129844410369992321098858766598693052781370888046009240373952512) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge60 : (q11EdgeS003G037082P08LogK : Rat) = (0 : Rat) := by simp only [q11EdgeS003G037082P08LogK, Int.cast_ofNat, Int.cast_zero]
  have hBridge61 : (q11EdgeS003G037082P08LogK : Rat) = N3.frac (0) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (0 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS003G037082P08LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1435926954199 : Int) * 549755813888 - (717963477099 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge70 : (q11EdgeS003G037082P08LogUp - q11EdgeS003G037082P08LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1435926954198 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (717963477099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 549755813888 * (1435926954198 : Int) = (1 : Int) * 1099511627776 * (717963477099 : Int) := rfl
  have hBridge76 : ((q11EdgeS003G037082P08LogUp - q11EdgeS003G037082P08LogDown) / q11EdgeS003G037082P08LogDown) = N3.frac (1) (1435926954198) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (6727586473950471401394488593102076562183922707421285866761538568034926032840151124978407895868573487132913539690478177359404855756206685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (10728926461413592090374771441639190739907800227653709886131007417113557660551811545362258201201129844410369992321098858766598693052781370888046009240373952512 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (160933896921203881355621571624587861098617003414805648291965111256703364908277173180433873018016947666155549884816482881498980395791720563320690138605609287680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((1795892175957986210851962046002050863880616038628108499741183929276780361165880004589359470288363898930226889774671119919393023305318072 : Int) * 10728926461413592090374771441639190739907800227653709886131007417113557660551811545362258201201129844410369992321098858766598693052781370888046009240373952512 - (86296882645986745050929438228156056835414512271893020347368370604972893065537840337353015486312612338112312704587546951571212144961804520318837531 : Int) * 6727586473950471401394488593102076562183922707421285866761538568034926032840151124978407895868573487132913539690478177359404855756206685) * (160933896921203881355621571624587861098617003414805648291965111256703364908277173180433873018016947666155549884816482881498980395791720563320690138605609287680 : Int) = (42960417890964194153072679235370361926748874990284207936767489869454171292138059057404692515031086193546411447692218181903478735649374073408510593099831308651 : Int) * 6727586473950471401394488593102076562183922707421285866761538568034926032840151124978407895868573487132913539690478177359404855756206685 * 10728926461413592090374771441639190739907800227653709886131007417113557660551811545362258201201129844410369992321098858766598693052781370888046009240373952512 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS003G037082P08LogY * q11EdgeS003G037082P08LogH0)) - ((2 : Rat) * ((q11EdgeS003G037082P08LogY * q11EdgeS003G037082P08LogP6) / ((1 : Rat) - (q11EdgeS003G037082P08LogY ^ 2))))) = N3.frac (42960417890964194153072679235370361926748874990284207936767489869454171292138059057404692515031086193546411447692218181903478735649374073408510593099831308651) (160933896921203881355621571624587861098617003414805648291965111256703364908277173180433873018016947666155549884816482881498980395791720563320690138605609287680) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (0 : Int) * (693147180559945309417 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS003G037082P08LogK : Rat) * L2.lo) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (160933896921203881355621571624587861098617003414805648291965111256703364908277173180433873018016947666155549884816482881498980395791720563320690138605609287680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (160933896921203881355621571624587861098617003414805648291965111256703364908277173180433873018016947666155549884816482881498980395791720563320690138605609287680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((42960417890964194153072679235370361926748874990284207936767489869454171292138059057404692515031086193546411447692218181903478735649374073408510593099831308651 : Int) * 1 + (0 : Int) * 160933896921203881355621571624587861098617003414805648291965111256703364908277173180433873018016947666155549884816482881498980395791720563320690138605609287680) * (160933896921203881355621571624587861098617003414805648291965111256703364908277173180433873018016947666155549884816482881498980395791720563320690138605609287680 : Int) = (42960417890964194153072679235370361926748874990284207936767489869454171292138059057404692515031086193546411447692218181903478735649374073408510593099831308651 : Int) * 160933896921203881355621571624587861098617003414805648291965111256703364908277173180433873018016947666155549884816482881498980395791720563320690138605609287680 * 1 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS003G037082P08LogY * q11EdgeS003G037082P08LogH0)) - ((2 : Rat) * ((q11EdgeS003G037082P08LogY * q11EdgeS003G037082P08LogP6) / ((1 : Rat) - (q11EdgeS003G037082P08LogY ^ 2))))) + ((q11EdgeS003G037082P08LogK : Rat) * L2.lo)) = N3.frac (42960417890964194153072679235370361926748874990284207936767489869454171292138059057404692515031086193546411447692218181903478735649374073408510593099831308651) (160933896921203881355621571624587861098617003414805648291965111256703364908277173180433873018016947666155549884816482881498980395791720563320690138605609287680) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (6727586473950471401394488593102076562183922707421285866761538568034926032840151124978407895868573487132913539690478177359404855756206685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (10728926461413592090374771441639190739907800227653709886131007417113557660551811545362258201201129844410369992321098858766598693052781370888046009240373952512 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (14630354265563989214147415602235260099874273037709604390178646477882124082570652107312170274365177060559595444074225716499907308708338233029153648964146298880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((1795892175957986210851962046002050863880616038628108499741183929276780361165880004589359470288363898930226889774671119919393023305318072 : Int) * 10728926461413592090374771441639190739907800227653709886131007417113557660551811545362258201201129844410369992321098858766598693052781370888046009240373952512 + (86296882645986745050929438228156056835414512271893020347368370604972893065537840337353015486312612338112312704587546951571212144961804520318837531 : Int) * 6727586473950471401394488593102076562183922707421285866761538568034926032840151124978407895868573487132913539690478177359404855756206685) * (14630354265563989214147415602235260099874273037709604390178646477882124082570652107312170274365177060559595444074225716499907308708338233029153648964146298880 : Int) = (3905492535777554602950207416990749552144868790486058482265843679988656582753385986306438884104697878012344528894144323912827740381500948887033157155399675871 : Int) * 6727586473950471401394488593102076562183922707421285866761538568034926032840151124978407895868573487132913539690478177359404855756206685 * 10728926461413592090374771441639190739907800227653709886131007417113557660551811545362258201201129844410369992321098858766598693052781370888046009240373952512 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS003G037082P08LogY * q11EdgeS003G037082P08LogH0)) + ((2 : Rat) * ((q11EdgeS003G037082P08LogY * q11EdgeS003G037082P08LogP6) / ((1 : Rat) - (q11EdgeS003G037082P08LogY ^ 2))))) = N3.frac (3905492535777554602950207416990749552144868790486058482265843679988656582753385986306438884104697878012344528894144323912827740381500948887033157155399675871) (14630354265563989214147415602235260099874273037709604390178646477882124082570652107312170274365177060559595444074225716499907308708338233029153648964146298880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (14630354265563989214147415602235260099874273037709604390178646477882124082570652107312170274365177060559595444074225716499907308708338233029153648964146298880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1435926954198 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (160933896921203881355621571624587861098617003414805648291965111256703364908277173180433873018016947666155549884816482881498980395791720563320690138605609287680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((3905492535777554602950207416990749552144868790486058482265843679988656582753385986306438884104697878012344528894144323912827740381500948887033157155399675871 : Int) * 1435926954198 + (1 : Int) * 14630354265563989214147415602235260099874273037709604390178646477882124082570652107312170274365177060559595444074225716499907308708338233029153648964146298880) * (160933896921203881355621571624587861098617003414805648291965111256703364908277173180433873018016947666155549884816482881498980395791720563320690138605609287680 : Int) = (42960417893665177292376176784348999467977143488168046682826306949856343657629219874279734279634022822960628398747717659363689199408574753853351172582721326741 : Int) * 14630354265563989214147415602235260099874273037709604390178646477882124082570652107312170274365177060559595444074225716499907308708338233029153648964146298880 * 1435926954198 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS003G037082P08LogY * q11EdgeS003G037082P08LogH0)) + ((2 : Rat) * ((q11EdgeS003G037082P08LogY * q11EdgeS003G037082P08LogP6) / ((1 : Rat) - (q11EdgeS003G037082P08LogY ^ 2))))) + ((q11EdgeS003G037082P08LogUp - q11EdgeS003G037082P08LogDown) / q11EdgeS003G037082P08LogDown)) = N3.frac (42960417893665177292376176784348999467977143488168046682826306949856343657629219874279734279634022822960628398747717659363689199408574753853351172582721326741) (160933896921203881355621571624587861098617003414805648291965111256703364908277173180433873018016947666155549884816482881498980395791720563320690138605609287680) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (0 : Int) * (693147180559945309418 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS003G037082P08LogK : Rat) * L2.hi) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (160933896921203881355621571624587861098617003414805648291965111256703364908277173180433873018016947666155549884816482881498980395791720563320690138605609287680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (160933896921203881355621571624587861098617003414805648291965111256703364908277173180433873018016947666155549884816482881498980395791720563320690138605609287680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((42960417893665177292376176784348999467977143488168046682826306949856343657629219874279734279634022822960628398747717659363689199408574753853351172582721326741 : Int) * 1 + (0 : Int) * 160933896921203881355621571624587861098617003414805648291965111256703364908277173180433873018016947666155549884816482881498980395791720563320690138605609287680) * (160933896921203881355621571624587861098617003414805648291965111256703364908277173180433873018016947666155549884816482881498980395791720563320690138605609287680 : Int) = (42960417893665177292376176784348999467977143488168046682826306949856343657629219874279734279634022822960628398747717659363689199408574753853351172582721326741 : Int) * 160933896921203881355621571624587861098617003414805648291965111256703364908277173180433873018016947666155549884816482881498980395791720563320690138605609287680 * 1 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS003G037082P08LogY * q11EdgeS003G037082P08LogH0)) + ((2 : Rat) * ((q11EdgeS003G037082P08LogY * q11EdgeS003G037082P08LogP6) / ((1 : Rat) - (q11EdgeS003G037082P08LogY ^ 2))))) + ((q11EdgeS003G037082P08LogUp - q11EdgeS003G037082P08LogDown) / q11EdgeS003G037082P08LogDown)) + ((q11EdgeS003G037082P08LogK : Rat) * L2.hi)) = N3.frac (42960417893665177292376176784348999467977143488168046682826306949856343657629219874279734279634022822960628398747717659363689199408574753853351172582721326741) (160933896921203881355621571624587861098617003414805648291965111256703364908277173180433873018016947666155549884816482881498980395791720563320690138605609287680) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (160933896921203881355621571624587861098617003414805648291965111256703364908277173180433873018016947666155549884816482881498980395791720563320690138605609287680 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (293508576557 : Int) * 160933896921203881355621571624587861098617003414805648291965111256703364908277173180433873018016947666155549884816482881498980395791720563320690138605609287680 ≤ (42960417890964194153072679235370361926748874990284207936767489869454171292138059057404692515031086193546411447692218181903478735649374073408510593099831308651 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 117717987905044260619576583469600342547711604443823120740003559431268578123331099997949003512295945817420294112913724335169312262761251141935301003213763772416 rfl
  have hInt114 : (42960417890964194153072679235370361926748874990284207936767489869454171292138059057404692515031086193546411447692218181903478735649374073408510593099831308651 : Int) * 1099511627776 < ((293508576557 : Int)+1) * 160933896921203881355621571624587861098617003414805648291965111256703364908277173180433873018016947666155549884816482881498980395791720563320690138605609287680 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 43215909016159620736044988154987518550905398970982527551961551825434786784946073182484869505721001848735255771902758546329668133030469421385389135391845515263 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS003G037082P08LogY * q11EdgeS003G037082P08LogH0)) - ((2 : Rat) * ((q11EdgeS003G037082P08LogY * q11EdgeS003G037082P08LogP6) / ((1 : Rat) - (q11EdgeS003G037082P08LogY ^ 2))))) + ((q11EdgeS003G037082P08LogK : Rat) * L2.lo))) = N3.frac (293508576557) 1099511627776 := root129_rdn_cert (293508576557 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (160933896921203881355621571624587861098617003414805648291965111256703364908277173180433873018016947666155549884816482881498980395791720563320690138605609287680 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((293508576577 : Int)-1) * 160933896921203881355621571624587861098617003414805648291965111256703364908277173180433873018016947666155549884816482881498980395791720563320690138605609287680 < (42960417893665177292376176784348999467977143488168046682826306949856343657629219874279734279634022822960628398747717659363689199408574753853351172582721326741 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29736314493289667830294771809026788168230490605144475902690851861615284368131829756263687886974501371908798080393978866115280995272037766893700500625173774335 rfl
  have hInt118 : (42960417893665177292376176784348999467977143488168046682826306949856343657629219874279734279634022822960628398747717659363689199408574753853351172582721326741 : Int) * 1099511627776 ≤ (293508576577 : Int) * 160933896921203881355621571624587861098617003414805648291965111256703364908277173180433873018016947666155549884816482881498980395791720563320690138605609287680 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 131197582427914213525326799815561072930386512809661172389274259395088080540145343424170185131042446294246751804422504015383699400519682796426989637980435513344 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS003G037082P08LogY * q11EdgeS003G037082P08LogH0)) + ((2 : Rat) * ((q11EdgeS003G037082P08LogY * q11EdgeS003G037082P08LogP6) / ((1 : Rat) - (q11EdgeS003G037082P08LogY ^ 2))))) + ((q11EdgeS003G037082P08LogUp - q11EdgeS003G037082P08LogDown) / q11EdgeS003G037082P08LogDown)) + ((q11EdgeS003G037082P08LogK : Rat) * L2.hi))) = N3.frac (293508576577) 1099511627776 := root129_rup_cert (293508576577 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS003G037082P08LogPositive.lo = N3.frac (293508576557) (1099511627776) := rfl
  have hBridge121 : q11EdgeS003G037082P08LogPositive.hi = N3.frac (293508576577) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (293508576557 : Int) * 1099511627776 = (293508576557 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS003G037082P08LogY * q11EdgeS003G037082P08LogH0)) - ((2 : Rat) * ((q11EdgeS003G037082P08LogY * q11EdgeS003G037082P08LogP6) / ((1 : Rat) - (q11EdgeS003G037082P08LogY ^ 2))))) + ((q11EdgeS003G037082P08LogK : Rat) * L2.lo))) = q11EdgeS003G037082P08LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (293508576577 : Int) * 1099511627776 = (293508576577 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS003G037082P08LogY * q11EdgeS003G037082P08LogH0)) + ((2 : Rat) * ((q11EdgeS003G037082P08LogY * q11EdgeS003G037082P08LogP6) / ((1 : Rat) - (q11EdgeS003G037082P08LogY ^ 2))))) + ((q11EdgeS003G037082P08LogUp - q11EdgeS003G037082P08LogDown) / q11EdgeS003G037082P08LogDown)) + ((q11EdgeS003G037082P08LogK : Rat) * L2.hi))) = q11EdgeS003G037082P08LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS003G037082P08LogValue : QI := ⟨((293508576557 : Rat) / 1099511627776), ((293508576577 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G037082P08LogValue_exact : logI q11EdgeS003G037082P08LogArgument = q11EdgeS003G037082P08LogValue := by
  refine q11LogI082_exact q11EdgeS003G037082P08LogArgument q11EdgeS003G037082P08LogK q11EdgeS003G037082P08LogPositive q11EdgeS003G037082P08LogValue q11EdgeS003G037082P08LogK_exact q11EdgeS003G037082P08LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G037082P08LogArgument = N3.frac (36330495147778789734765360043590876556414001) (27818825840013550286627689322685000025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (27818825840013550286627689322685000025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27818825840013550286627689322685000024999999 rfl
  have hInt7 : (0 : Int) * 27818825840013550286627689322685000025000000 < (36330495147778789734765360043590876556414001 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 36330495147778789734765360043590876556414000 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G037082P08LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G037082P08LogPositive.lo = N3.frac (293508576557) (1099511627776) := rfl
  have hBridge10 : q11EdgeS003G037082P08LogPositive.hi = N3.frac (293508576577) (1099511627776) := rfl
  have hBridge11 : q11EdgeS003G037082P08LogValue.lo = N3.frac (293508576557) (1099511627776) := rfl
  have hBridge12 : q11EdgeS003G037082P08LogValue.hi = N3.frac (293508576577) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (293508576557 : Int) * 1099511627776 = (293508576557 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS003G037082P08LogPositive.lo = q11EdgeS003G037082P08LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (293508576577 : Int) * 1099511627776 = (293508576577 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS003G037082P08LogPositive.hi = q11EdgeS003G037082P08LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G037082P08AtanMagnitude : Rat := ((5397847442222334175751 : Rat) / 2682114490150000000000)
def q11EdgeS003G037082P08AtanReduced : Rat := ((2682114490150000000000 : Rat) / 5397847442222334175751)
def q11EdgeS003G037082P08AtanRatio : Rat := ((-33618461922334175751 : Rat) / 13477809374594668351502)
def q11EdgeS003G037082P08AtanDown : Rat := ((-2742574017 : Rat) / 1099511627776)
def q11EdgeS003G037082P08AtanUp : Rat := ((-42852719 : Rat) / 17179869184)
def q11EdgeS003G037082P08AtanIndex : Nat := 2
theorem q11EdgeS003G037082P08AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G037082P08AtanArgument = q11EdgeS003G037082P08AtanMagnitude := by
  have hBridge1 : q11EdgeS003G037082P08AtanArgument = N3.frac (5397847442222334175751) (2682114490150000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (2682114490150000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2682114490149999999999 rfl
  have hInt5 : (0 : Int) * 2682114490150000000000 ≤ (5397847442222334175751 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5397847442222334175751 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G037082P08AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G037082P08AtanMagnitude = N3.frac (5397847442222334175751) (2682114490150000000000) := rfl
  have hInt8 : (2682114490150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2682114490150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5397847442222334175751 : Int) * 2682114490150000000000 = (5397847442222334175751 : Int) * 2682114490150000000000 := rfl
  have hBridge11 : q11EdgeS003G037082P08AtanArgument = q11EdgeS003G037082P08AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G037082P08AtanReduced_exact : q11AtanPArg082 q11EdgeS003G037082P08AtanMagnitude = q11EdgeS003G037082P08AtanReduced := by
  have hBridge1 : q11EdgeS003G037082P08AtanMagnitude = N3.frac (5397847442222334175751) (2682114490150000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (2682114490150000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2682114490149999999999 rfl
  have hInt5 : (1 : Int) * 2682114490150000000000 < (5397847442222334175751 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2715732952072334175750 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G037082P08AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2682114490150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (5397847442222334175751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5397847442222334175751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 2682114490150000000000 * (5397847442222334175751 : Int) = (2682114490150000000000 : Int) * 1 * (5397847442222334175751 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G037082P08AtanMagnitude) = N3.frac (2682114490150000000000) (5397847442222334175751) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G037082P08AtanReduced = N3.frac (2682114490150000000000) (5397847442222334175751) := rfl
  have hInt14 : (5397847442222334175751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5397847442222334175751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2682114490150000000000 : Int) * 5397847442222334175751 = (2682114490150000000000 : Int) * 5397847442222334175751 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G037082P08AtanMagnitude) = q11EdgeS003G037082P08AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G037082P08AtanIndex_exact : atIdx q11EdgeS003G037082P08AtanReduced = q11EdgeS003G037082P08AtanIndex := by
  have hBridge1 : q11EdgeS003G037082P08AtanReduced = N3.frac (2682114490150000000000) (5397847442222334175751) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (5397847442222334175751 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5397847442222334175750 rfl
  have hInt12 : (1 : Int) * 5397847442222334175751 ≤ (2682114490150000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16059068478977665824249 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G037082P08AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (5397847442222334175751 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5397847442222334175750 rfl
  have hInt24 : (3 : Int) * 5397847442222334175751 ≤ (2682114490150000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5263373594532997472747 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS003G037082P08AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (5397847442222334175751 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5397847442222334175750 rfl
  have hInt35 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt36 : (2682114490150000000000 : Int) * 8 < (5 : Int) * 5397847442222334175751 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5532321289911670878754 rfl
  have hBridge37 : q11EdgeS003G037082P08AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS003G037082P08AtanIndex]
theorem q11EdgeS003G037082P08AtanRatio_exact : (q11EdgeS003G037082P08AtanReduced - (q11EdgeS003G037082P08AtanIndex : Rat) / 4) / (1 + q11EdgeS003G037082P08AtanReduced * ((q11EdgeS003G037082P08AtanIndex : Rat) / 4)) = q11EdgeS003G037082P08AtanRatio := by
  have hBridge1 : q11EdgeS003G037082P08AtanReduced = N3.frac (2682114490150000000000) (5397847442222334175751) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS003G037082P08AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS003G037082P08AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS003G037082P08AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G037082P08AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (5397847442222334175751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (10795694884444668351502 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((2682114490150000000000 : Int) * 2 - (1 : Int) * 5397847442222334175751) * (10795694884444668351502 : Int) = (-33618461922334175751 : Int) * 5397847442222334175751 * 2 := rfl
  have hBridge16 : (q11EdgeS003G037082P08AtanReduced - ((q11EdgeS003G037082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (-33618461922334175751) (10795694884444668351502) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (5397847442222334175751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5397847442222334175751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2682114490150000000000 : Int) * (1 : Int) * (5397847442222334175751 : Int) = (1341057245075000000000 : Int) * 5397847442222334175751 * 2 := rfl
  have hBridge22 : (q11EdgeS003G037082P08AtanReduced * ((q11EdgeS003G037082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (1341057245075000000000) (5397847442222334175751) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (5397847442222334175751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5397847442222334175751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 5397847442222334175751 + (1341057245075000000000 : Int) * 1) * (5397847442222334175751 : Int) = (6738904687297334175751 : Int) * 1 * 5397847442222334175751 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G037082P08AtanReduced * ((q11EdgeS003G037082P08AtanIndex : Rat) / (4 : Rat)))) = N3.frac (6738904687297334175751) (5397847442222334175751) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (10795694884444668351502 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (5397847442222334175751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (13477809374594668351502 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (6738904687297334175751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-33618461922334175751 : Int) * 5397847442222334175751 * (13477809374594668351502 : Int) = (-33618461922334175751 : Int) * 10795694884444668351502 * (6738904687297334175751 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G037082P08AtanReduced - ((q11EdgeS003G037082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G037082P08AtanReduced * ((q11EdgeS003G037082P08AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-33618461922334175751) (13477809374594668351502) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G037082P08AtanRatio = N3.frac (-33618461922334175751) (13477809374594668351502) := rfl
  have hInt35 : (13477809374594668351502 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (13477809374594668351502 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-33618461922334175751 : Int) * 13477809374594668351502 = (-33618461922334175751 : Int) * 13477809374594668351502 := rfl
  have hBridge38 : ((q11EdgeS003G037082P08AtanReduced - ((q11EdgeS003G037082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G037082P08AtanReduced * ((q11EdgeS003G037082P08AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G037082P08AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G037082P08AtanDown_exact : rdn q11EdgeS003G037082P08AtanRatio = q11EdgeS003G037082P08AtanDown := by
  have hBridge1 : q11EdgeS003G037082P08AtanRatio = N3.frac (-33618461922334175751) (13477809374594668351502) := rfl
  have hInt2 : 0 < (13477809374594668351502 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-2742574017 : Int) * 13477809374594668351502 ≤ (-33618461922334175751 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5291233658144330863758 rfl
  have hInt4 : (-33618461922334175751 : Int) * 1099511627776 < ((-2742574017 : Int)+1) * 13477809374594668351502 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8186575716450337487743 rfl
  have hBridge5 : (rdn q11EdgeS003G037082P08AtanRatio) = N3.frac (-2742574017) 1099511627776 := root129_rdn_cert (-2742574017 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G037082P08AtanDown = N3.frac (-2742574017) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-2742574017 : Int) * 1099511627776 = (-2742574017 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G037082P08AtanRatio) = q11EdgeS003G037082P08AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G037082P08AtanUp_exact : rup q11EdgeS003G037082P08AtanRatio = q11EdgeS003G037082P08AtanUp := by
  have hBridge1 : q11EdgeS003G037082P08AtanRatio = N3.frac (-33618461922334175751) (13477809374594668351502) := rfl
  have hInt2 : 0 < (13477809374594668351502 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-2742574016 : Int)-1) * 13477809374594668351502 < (-33618461922334175751 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5291233658144330863757 rfl
  have hInt4 : (-33618461922334175751 : Int) * 1099511627776 ≤ (-2742574016 : Int) * 13477809374594668351502 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8186575716450337487744 rfl
  have hBridge5 : (rup q11EdgeS003G037082P08AtanRatio) = N3.frac (-2742574016) 1099511627776 := root129_rup_cert (-2742574016 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G037082P08AtanUp = N3.frac (-42852719) (17179869184) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-2742574016 : Int) * 17179869184 = (-42852719 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G037082P08AtanRatio) = q11EdgeS003G037082P08AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G037082P08AtanH0 : Rat := ((994164141231911972038072080723035306733053790462118935215122544479172716696936429656841526034841982119184813000226217533277 : Rat) / (385 * 2 ^ 400))
def q11EdgeS003G037082P08AtanH1 : Rat := ((822351938918984386079205403142103253574270533090658744493644615080247597515592770387673362143694441 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS003G037082P08AtanH2 : Rat := ((136046619376150039948198049205888882003986261778528433710644568722243185757 : Rat) / (385 * 2 ^ 240))
def q11EdgeS003G037082P08AtanH3 : Rat := ((16076440213725493071422819240936227886645216585991 : Rat) / (77 * 2 ^ 160))
def q11EdgeS003G037082P08AtanH4 : Rat := ((13298116320350772410121335 : Rat) / (99 * 2 ^ 80))
def q11EdgeS003G037082P08AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G037082P08AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G037082P08AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G037082P08AtanP1 : Rat := ((7521712238723516289 : Rat) / (1 * 2 ^ 80))
def q11EdgeS003G037082P08AtanP2 : Rat := ((56576155002163131295250765384448331521 : Rat) / (1 * 2 ^ 160))
def q11EdgeS003G037082P08AtanP3 : Rat := ((425549557499689110848942328998431387175552569132315645569 : Rat) / (1 * 2 ^ 240))
def q11EdgeS003G037082P08AtanP4 : Rat := ((3200861314828788302895595269518860041173632177725257618898246739280722173441 : Rat) / (1 * 2 ^ 320))
def q11EdgeS003G037082P08AtanP5 : Rat := ((24075957726204343152709635358312546987353133466606994791648449429585639038859866907126046680449 : Rat) / (1 * 2 ^ 400))
def q11EdgeS003G037082P08AtanP6 : Rat := ((181092425888181208768671811548668035372713574521853066119025600561334234751540786847470612420570263584341229333761 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS003G037082P08AtanH6_exact : hsum (-q11EdgeS003G037082P08AtanDown ^ 2) 6 0 = q11EdgeS003G037082P08AtanH6 := by
  have hBridge1 : q11EdgeS003G037082P08AtanDown = N3.frac (-2742574017) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-2742574017 : Int) * (-2742574017 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7521712238723516289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G037082P08AtanDown * q11EdgeS003G037082P08AtanDown) = N3.frac (7521712238723516289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G037082P08AtanDown ^ 2) = (q11EdgeS003G037082P08AtanDown * q11EdgeS003G037082P08AtanDown) := pow_two q11EdgeS003G037082P08AtanDown
  have hBridge8 : (q11EdgeS003G037082P08AtanDown ^ 2) = N3.frac (7521712238723516289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G037082P08AtanDown ^ 2)) = N3.frac (-7521712238723516289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7521712238723516289) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G037082P08AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G037082P08AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G037082P08AtanH5_exact : hsum (-q11EdgeS003G037082P08AtanDown ^ 2) 5 1 = q11EdgeS003G037082P08AtanH5 := by
  have hBridge1 : q11EdgeS003G037082P08AtanDown = N3.frac (-2742574017) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-2742574017 : Int) * (-2742574017 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7521712238723516289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G037082P08AtanDown * q11EdgeS003G037082P08AtanDown) = N3.frac (7521712238723516289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G037082P08AtanDown ^ 2) = (q11EdgeS003G037082P08AtanDown * q11EdgeS003G037082P08AtanDown) := pow_two q11EdgeS003G037082P08AtanDown
  have hBridge8 : (q11EdgeS003G037082P08AtanDown ^ 2) = N3.frac (7521712238723516289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G037082P08AtanDown ^ 2)) = N3.frac (-7521712238723516289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7521712238723516289) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G037082P08AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G037082P08AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-7521712238723516289 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G037082P08AtanDown ^ 2)) * q11EdgeS003G037082P08AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G037082P08AtanDown ^ 2)) * q11EdgeS003G037082P08AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G037082P08AtanDown ^ 2)) * q11EdgeS003G037082P08AtanH6)) = q11EdgeS003G037082P08AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G037082P08AtanDown ^ 2) 5 0 q11EdgeS003G037082P08AtanH6 q11EdgeS003G037082P08AtanH5 q11EdgeS003G037082P08AtanH6_exact hBridge33
private theorem root158SharedFracBridge_fce18f2845e96033 : q11EdgeS003G037082P08AtanH4 = N3.frac (13298116320350772410121335) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G037082P08AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G037082P08AtanH4_exact : hsum (-q11EdgeS003G037082P08AtanDown ^ 2) 4 2 = q11EdgeS003G037082P08AtanH4 := by
  have hBridge1 : q11EdgeS003G037082P08AtanDown = N3.frac (-2742574017) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-2742574017 : Int) * (-2742574017 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7521712238723516289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G037082P08AtanDown * q11EdgeS003G037082P08AtanDown) = N3.frac (7521712238723516289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G037082P08AtanDown ^ 2) = (q11EdgeS003G037082P08AtanDown * q11EdgeS003G037082P08AtanDown) := pow_two q11EdgeS003G037082P08AtanDown
  have hBridge8 : (q11EdgeS003G037082P08AtanDown ^ 2) = N3.frac (7521712238723516289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G037082P08AtanDown ^ 2)) = N3.frac (-7521712238723516289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7521712238723516289) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G037082P08AtanH4 = N3.frac (13298116320350772410121335) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_fce18f2845e96033
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G037082P08AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-7521712238723516289 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-7521712238723516289 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G037082P08AtanDown ^ 2)) * q11EdgeS003G037082P08AtanH5) = N3.frac (-7521712238723516289) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-7521712238723516289 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13298116320350772410121335 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G037082P08AtanDown ^ 2)) * q11EdgeS003G037082P08AtanH5)) = N3.frac (13298116320350772410121335) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13298116320350772410121335 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13298116320350772410121335 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G037082P08AtanDown ^ 2)) * q11EdgeS003G037082P08AtanH5)) = q11EdgeS003G037082P08AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G037082P08AtanDown ^ 2) 4 1 q11EdgeS003G037082P08AtanH5 q11EdgeS003G037082P08AtanH4 q11EdgeS003G037082P08AtanH5_exact hBridge33
private theorem root158SharedFracBridge_479c22c05c5ecfae : q11EdgeS003G037082P08AtanH3 = N3.frac (16076440213725493071422819240936227886645216585991) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G037082P08AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G037082P08AtanH3_exact : hsum (-q11EdgeS003G037082P08AtanDown ^ 2) 3 3 = q11EdgeS003G037082P08AtanH3 := by
  have hBridge1 : q11EdgeS003G037082P08AtanDown = N3.frac (-2742574017) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-2742574017 : Int) * (-2742574017 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7521712238723516289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G037082P08AtanDown * q11EdgeS003G037082P08AtanDown) = N3.frac (7521712238723516289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G037082P08AtanDown ^ 2) = (q11EdgeS003G037082P08AtanDown * q11EdgeS003G037082P08AtanDown) := pow_two q11EdgeS003G037082P08AtanDown
  have hBridge8 : (q11EdgeS003G037082P08AtanDown ^ 2) = N3.frac (7521712238723516289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G037082P08AtanDown ^ 2)) = N3.frac (-7521712238723516289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7521712238723516289) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G037082P08AtanH3 = N3.frac (16076440213725493071422819240936227886645216585991) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_479c22c05c5ecfae
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G037082P08AtanH4 = N3.frac (13298116320350772410121335) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_fce18f2845e96033
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-7521712238723516289 : Int) * (13298116320350772410121335 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-11113844919861259673416991840761367148769535 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G037082P08AtanDown ^ 2)) * q11EdgeS003G037082P08AtanH4) = N3.frac (-11113844919861259673416991840761367148769535) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-11113844919861259673416991840761367148769535 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16076440213725493071422819240936227886645216585991 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G037082P08AtanDown ^ 2)) * q11EdgeS003G037082P08AtanH4)) = N3.frac (16076440213725493071422819240936227886645216585991) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16076440213725493071422819240936227886645216585991 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16076440213725493071422819240936227886645216585991 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G037082P08AtanDown ^ 2)) * q11EdgeS003G037082P08AtanH4)) = q11EdgeS003G037082P08AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G037082P08AtanDown ^ 2) 3 2 q11EdgeS003G037082P08AtanH4 q11EdgeS003G037082P08AtanH3 q11EdgeS003G037082P08AtanH4_exact hBridge33
private theorem root158SharedFracBridge_20853ec19a289a29 : q11EdgeS003G037082P08AtanH2 = N3.frac (136046619376150039948198049205888882003986261778528433710644568722243185757) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G037082P08AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G037082P08AtanH2_exact : hsum (-q11EdgeS003G037082P08AtanDown ^ 2) 2 4 = q11EdgeS003G037082P08AtanH2 := by
  have hBridge1 : q11EdgeS003G037082P08AtanDown = N3.frac (-2742574017) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-2742574017 : Int) * (-2742574017 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7521712238723516289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G037082P08AtanDown * q11EdgeS003G037082P08AtanDown) = N3.frac (7521712238723516289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G037082P08AtanDown ^ 2) = (q11EdgeS003G037082P08AtanDown * q11EdgeS003G037082P08AtanDown) := pow_two q11EdgeS003G037082P08AtanDown
  have hBridge8 : (q11EdgeS003G037082P08AtanDown ^ 2) = N3.frac (7521712238723516289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G037082P08AtanDown ^ 2)) = N3.frac (-7521712238723516289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7521712238723516289) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G037082P08AtanH2 = N3.frac (136046619376150039948198049205888882003986261778528433710644568722243185757) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_20853ec19a289a29
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G037082P08AtanH3 = N3.frac (16076440213725493071422819240936227886645216585991) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_479c22c05c5ecfae
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-7521712238723516289 : Int) * (16076440213725493071422819240936227886645216585991 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-120922357110685943171670263168742945999656178845212943821755457707399 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G037082P08AtanDown ^ 2)) * q11EdgeS003G037082P08AtanH3) = N3.frac (-120922357110685943171670263168742945999656178845212943821755457707399) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-120922357110685943171670263168742945999656178845212943821755457707399 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (136046619376150039948198049205888882003986261778528433710644568722243185757 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G037082P08AtanDown ^ 2)) * q11EdgeS003G037082P08AtanH3)) = N3.frac (136046619376150039948198049205888882003986261778528433710644568722243185757) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (136046619376150039948198049205888882003986261778528433710644568722243185757 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (136046619376150039948198049205888882003986261778528433710644568722243185757 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G037082P08AtanDown ^ 2)) * q11EdgeS003G037082P08AtanH3)) = q11EdgeS003G037082P08AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G037082P08AtanDown ^ 2) 2 3 q11EdgeS003G037082P08AtanH3 q11EdgeS003G037082P08AtanH2 q11EdgeS003G037082P08AtanH3_exact hBridge33
private theorem root158SharedFracBridge_12446b7b42b245b8 : q11EdgeS003G037082P08AtanH1 = N3.frac (822351938918984386079205403142103253574270533090658744493644615080247597515592770387673362143694441) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G037082P08AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G037082P08AtanH1_exact : hsum (-q11EdgeS003G037082P08AtanDown ^ 2) 1 5 = q11EdgeS003G037082P08AtanH1 := by
  have hBridge1 : q11EdgeS003G037082P08AtanDown = N3.frac (-2742574017) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-2742574017 : Int) * (-2742574017 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7521712238723516289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G037082P08AtanDown * q11EdgeS003G037082P08AtanDown) = N3.frac (7521712238723516289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G037082P08AtanDown ^ 2) = (q11EdgeS003G037082P08AtanDown * q11EdgeS003G037082P08AtanDown) := pow_two q11EdgeS003G037082P08AtanDown
  have hBridge8 : (q11EdgeS003G037082P08AtanDown ^ 2) = N3.frac (7521712238723516289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G037082P08AtanDown ^ 2)) = N3.frac (-7521712238723516289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7521712238723516289) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G037082P08AtanH1 = N3.frac (822351938918984386079205403142103253574270533090658744493644615080247597515592770387673362143694441) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_12446b7b42b245b8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G037082P08AtanH2 = N3.frac (136046619376150039948198049205888882003986261778528433710644568722243185757) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_20853ec19a289a29
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-7521712238723516289 : Int) * (136046619376150039948198049205888882003986261778528433710644568722243185757 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-1023303521998547625984577724770182590236005550857311988801310435665636651280457055680442295773 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G037082P08AtanDown ^ 2)) * q11EdgeS003G037082P08AtanH2) = N3.frac (-1023303521998547625984577724770182590236005550857311988801310435665636651280457055680442295773) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-1023303521998547625984577724770182590236005550857311988801310435665636651280457055680442295773 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (822351938918984386079205403142103253574270533090658744493644615080247597515592770387673362143694441 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G037082P08AtanDown ^ 2)) * q11EdgeS003G037082P08AtanH2)) = N3.frac (822351938918984386079205403142103253574270533090658744493644615080247597515592770387673362143694441) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (822351938918984386079205403142103253574270533090658744493644615080247597515592770387673362143694441 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (822351938918984386079205403142103253574270533090658744493644615080247597515592770387673362143694441 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G037082P08AtanDown ^ 2)) * q11EdgeS003G037082P08AtanH2)) = q11EdgeS003G037082P08AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G037082P08AtanDown ^ 2) 1 4 q11EdgeS003G037082P08AtanH2 q11EdgeS003G037082P08AtanH1 q11EdgeS003G037082P08AtanH2_exact hBridge33
private theorem root158SharedFracBridge_f1a8950b895dbf67 : q11EdgeS003G037082P08AtanH0 = N3.frac (994164141231911972038072080723035306733053790462118935215122544479172716696936429656841526034841982119184813000226217533277) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G037082P08AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G037082P08AtanH0_exact : hsum (-q11EdgeS003G037082P08AtanDown ^ 2) 0 6 = q11EdgeS003G037082P08AtanH0 := by
  have hBridge1 : q11EdgeS003G037082P08AtanDown = N3.frac (-2742574017) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-2742574017 : Int) * (-2742574017 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7521712238723516289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G037082P08AtanDown * q11EdgeS003G037082P08AtanDown) = N3.frac (7521712238723516289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G037082P08AtanDown ^ 2) = (q11EdgeS003G037082P08AtanDown * q11EdgeS003G037082P08AtanDown) := pow_two q11EdgeS003G037082P08AtanDown
  have hBridge8 : (q11EdgeS003G037082P08AtanDown ^ 2) = N3.frac (7521712238723516289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G037082P08AtanDown ^ 2)) = N3.frac (-7521712238723516289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7521712238723516289) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G037082P08AtanH0 = N3.frac (994164141231911972038072080723035306733053790462118935215122544479172716696936429656841526034841982119184813000226217533277) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_f1a8950b895dbf67
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G037082P08AtanH1 = N3.frac (822351938918984386079205403142103253574270533090658744493644615080247597515592770387673362143694441) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_12446b7b42b245b8
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-7521712238723516289 : Int) * (822351938918984386079205403142103253574270533090658744493644615080247597515592770387673362143694441 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-2061831547834979456800498124264883882939777132117224681307788976617779547430275571934978011082983637908209281567416483 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G037082P08AtanDown ^ 2)) * q11EdgeS003G037082P08AtanH1) = N3.frac (-2061831547834979456800498124264883882939777132117224681307788976617779547430275571934978011082983637908209281567416483) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-2061831547834979456800498124264883882939777132117224681307788976617779547430275571934978011082983637908209281567416483 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (994164141231911972038072080723035306733053790462118935215122544479172716696936429656841526034841982119184813000226217533277 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G037082P08AtanDown ^ 2)) * q11EdgeS003G037082P08AtanH1)) = N3.frac (994164141231911972038072080723035306733053790462118935215122544479172716696936429656841526034841982119184813000226217533277) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (994164141231911972038072080723035306733053790462118935215122544479172716696936429656841526034841982119184813000226217533277 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (994164141231911972038072080723035306733053790462118935215122544479172716696936429656841526034841982119184813000226217533277 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G037082P08AtanDown ^ 2)) * q11EdgeS003G037082P08AtanH1)) = q11EdgeS003G037082P08AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G037082P08AtanDown ^ 2) 0 5 q11EdgeS003G037082P08AtanH1 q11EdgeS003G037082P08AtanH0 q11EdgeS003G037082P08AtanH1_exact hBridge33
theorem q11EdgeS003G037082P08AtanP0_exact : (q11EdgeS003G037082P08AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G037082P08AtanP0 := by
  have hBridge1 : q11EdgeS003G037082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G037082P08AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_9325e0a22ba4b593 : q11EdgeS003G037082P08AtanP1 = N3.frac (7521712238723516289) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G037082P08AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G037082P08AtanP1_exact : (q11EdgeS003G037082P08AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G037082P08AtanP1 := by
  have hBridge1 : q11EdgeS003G037082P08AtanP1 = N3.frac (7521712238723516289) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_9325e0a22ba4b593
  have hBridge2 : q11EdgeS003G037082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G037082P08AtanDown = N3.frac (-2742574017) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-2742574017 : Int) * (-2742574017 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7521712238723516289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G037082P08AtanDown * q11EdgeS003G037082P08AtanDown) = N3.frac (7521712238723516289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G037082P08AtanDown ^ 2) = (q11EdgeS003G037082P08AtanDown * q11EdgeS003G037082P08AtanDown) := pow_two q11EdgeS003G037082P08AtanDown
  have hBridge10 : (q11EdgeS003G037082P08AtanDown ^ 2) = N3.frac (7521712238723516289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (7521712238723516289 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7521712238723516289 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G037082P08AtanP0 * (q11EdgeS003G037082P08AtanDown ^ 2)) = N3.frac (7521712238723516289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7521712238723516289 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (7521712238723516289 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G037082P08AtanP0 * (q11EdgeS003G037082P08AtanDown ^ 2)) = q11EdgeS003G037082P08AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G037082P08AtanDown ^ 2) 0 q11EdgeS003G037082P08AtanP0 q11EdgeS003G037082P08AtanP1 q11EdgeS003G037082P08AtanP0_exact hBridge19
private theorem root158SharedFracBridge_0867463bc1100f6f : q11EdgeS003G037082P08AtanP2 = N3.frac (56576155002163131295250765384448331521) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G037082P08AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G037082P08AtanP2_exact : (q11EdgeS003G037082P08AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G037082P08AtanP2 := by
  have hBridge1 : q11EdgeS003G037082P08AtanP2 = N3.frac (56576155002163131295250765384448331521) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_0867463bc1100f6f
  have hBridge2 : q11EdgeS003G037082P08AtanP1 = N3.frac (7521712238723516289) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_9325e0a22ba4b593
  have hBridge3 : q11EdgeS003G037082P08AtanDown = N3.frac (-2742574017) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-2742574017 : Int) * (-2742574017 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7521712238723516289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G037082P08AtanDown * q11EdgeS003G037082P08AtanDown) = N3.frac (7521712238723516289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G037082P08AtanDown ^ 2) = (q11EdgeS003G037082P08AtanDown * q11EdgeS003G037082P08AtanDown) := pow_two q11EdgeS003G037082P08AtanDown
  have hBridge10 : (q11EdgeS003G037082P08AtanDown ^ 2) = N3.frac (7521712238723516289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7521712238723516289 : Int) * (7521712238723516289 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (56576155002163131295250765384448331521 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G037082P08AtanP1 * (q11EdgeS003G037082P08AtanDown ^ 2)) = N3.frac (56576155002163131295250765384448331521) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (56576155002163131295250765384448331521 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (56576155002163131295250765384448331521 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G037082P08AtanP1 * (q11EdgeS003G037082P08AtanDown ^ 2)) = q11EdgeS003G037082P08AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G037082P08AtanDown ^ 2) 1 q11EdgeS003G037082P08AtanP1 q11EdgeS003G037082P08AtanP2 q11EdgeS003G037082P08AtanP1_exact hBridge19
private theorem root158SharedFracBridge_e9cfc1b6945324c2 : q11EdgeS003G037082P08AtanP3 = N3.frac (425549557499689110848942328998431387175552569132315645569) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G037082P08AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G037082P08AtanP3_exact : (q11EdgeS003G037082P08AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G037082P08AtanP3 := by
  have hBridge1 : q11EdgeS003G037082P08AtanP3 = N3.frac (425549557499689110848942328998431387175552569132315645569) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_e9cfc1b6945324c2
  have hBridge2 : q11EdgeS003G037082P08AtanP2 = N3.frac (56576155002163131295250765384448331521) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_0867463bc1100f6f
  have hBridge3 : q11EdgeS003G037082P08AtanDown = N3.frac (-2742574017) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-2742574017 : Int) * (-2742574017 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7521712238723516289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G037082P08AtanDown * q11EdgeS003G037082P08AtanDown) = N3.frac (7521712238723516289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G037082P08AtanDown ^ 2) = (q11EdgeS003G037082P08AtanDown * q11EdgeS003G037082P08AtanDown) := pow_two q11EdgeS003G037082P08AtanDown
  have hBridge10 : (q11EdgeS003G037082P08AtanDown ^ 2) = N3.frac (7521712238723516289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (56576155002163131295250765384448331521 : Int) * (7521712238723516289 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (425549557499689110848942328998431387175552569132315645569 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G037082P08AtanP2 * (q11EdgeS003G037082P08AtanDown ^ 2)) = N3.frac (425549557499689110848942328998431387175552569132315645569) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (425549557499689110848942328998431387175552569132315645569 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (425549557499689110848942328998431387175552569132315645569 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G037082P08AtanP2 * (q11EdgeS003G037082P08AtanDown ^ 2)) = q11EdgeS003G037082P08AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G037082P08AtanDown ^ 2) 2 q11EdgeS003G037082P08AtanP2 q11EdgeS003G037082P08AtanP3 q11EdgeS003G037082P08AtanP2_exact hBridge19
private theorem root158SharedFracBridge_eb18df083396bdb0 : q11EdgeS003G037082P08AtanP4 = N3.frac (3200861314828788302895595269518860041173632177725257618898246739280722173441) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G037082P08AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G037082P08AtanP4_exact : (q11EdgeS003G037082P08AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G037082P08AtanP4 := by
  have hBridge1 : q11EdgeS003G037082P08AtanP4 = N3.frac (3200861314828788302895595269518860041173632177725257618898246739280722173441) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_eb18df083396bdb0
  have hBridge2 : q11EdgeS003G037082P08AtanP3 = N3.frac (425549557499689110848942328998431387175552569132315645569) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_e9cfc1b6945324c2
  have hBridge3 : q11EdgeS003G037082P08AtanDown = N3.frac (-2742574017) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-2742574017 : Int) * (-2742574017 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7521712238723516289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G037082P08AtanDown * q11EdgeS003G037082P08AtanDown) = N3.frac (7521712238723516289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G037082P08AtanDown ^ 2) = (q11EdgeS003G037082P08AtanDown * q11EdgeS003G037082P08AtanDown) := pow_two q11EdgeS003G037082P08AtanDown
  have hBridge10 : (q11EdgeS003G037082P08AtanDown ^ 2) = N3.frac (7521712238723516289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (425549557499689110848942328998431387175552569132315645569 : Int) * (7521712238723516289 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (3200861314828788302895595269518860041173632177725257618898246739280722173441 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G037082P08AtanP3 * (q11EdgeS003G037082P08AtanDown ^ 2)) = N3.frac (3200861314828788302895595269518860041173632177725257618898246739280722173441) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3200861314828788302895595269518860041173632177725257618898246739280722173441 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (3200861314828788302895595269518860041173632177725257618898246739280722173441 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G037082P08AtanP3 * (q11EdgeS003G037082P08AtanDown ^ 2)) = q11EdgeS003G037082P08AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G037082P08AtanDown ^ 2) 3 q11EdgeS003G037082P08AtanP3 q11EdgeS003G037082P08AtanP4 q11EdgeS003G037082P08AtanP3_exact hBridge19
private theorem root158SharedFracBridge_34a1f4734dc20697 : q11EdgeS003G037082P08AtanP5 = N3.frac (24075957726204343152709635358312546987353133466606994791648449429585639038859866907126046680449) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G037082P08AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G037082P08AtanP5_exact : (q11EdgeS003G037082P08AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G037082P08AtanP5 := by
  have hBridge1 : q11EdgeS003G037082P08AtanP5 = N3.frac (24075957726204343152709635358312546987353133466606994791648449429585639038859866907126046680449) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_34a1f4734dc20697
  have hBridge2 : q11EdgeS003G037082P08AtanP4 = N3.frac (3200861314828788302895595269518860041173632177725257618898246739280722173441) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_eb18df083396bdb0
  have hBridge3 : q11EdgeS003G037082P08AtanDown = N3.frac (-2742574017) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-2742574017 : Int) * (-2742574017 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7521712238723516289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G037082P08AtanDown * q11EdgeS003G037082P08AtanDown) = N3.frac (7521712238723516289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G037082P08AtanDown ^ 2) = (q11EdgeS003G037082P08AtanDown * q11EdgeS003G037082P08AtanDown) := pow_two q11EdgeS003G037082P08AtanDown
  have hBridge10 : (q11EdgeS003G037082P08AtanDown ^ 2) = N3.frac (7521712238723516289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3200861314828788302895595269518860041173632177725257618898246739280722173441 : Int) * (7521712238723516289 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (24075957726204343152709635358312546987353133466606994791648449429585639038859866907126046680449 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G037082P08AtanP4 * (q11EdgeS003G037082P08AtanDown ^ 2)) = N3.frac (24075957726204343152709635358312546987353133466606994791648449429585639038859866907126046680449) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (24075957726204343152709635358312546987353133466606994791648449429585639038859866907126046680449 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (24075957726204343152709635358312546987353133466606994791648449429585639038859866907126046680449 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G037082P08AtanP4 * (q11EdgeS003G037082P08AtanDown ^ 2)) = q11EdgeS003G037082P08AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G037082P08AtanDown ^ 2) 4 q11EdgeS003G037082P08AtanP4 q11EdgeS003G037082P08AtanP5 q11EdgeS003G037082P08AtanP4_exact hBridge19
private theorem root158SharedFracBridge_e9565a7933ea1999 : q11EdgeS003G037082P08AtanP6 = N3.frac (181092425888181208768671811548668035372713574521853066119025600561334234751540786847470612420570263584341229333761) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS003G037082P08AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G037082P08AtanP6_exact : (q11EdgeS003G037082P08AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G037082P08AtanP6 := by
  have hBridge1 : q11EdgeS003G037082P08AtanP6 = N3.frac (181092425888181208768671811548668035372713574521853066119025600561334234751540786847470612420570263584341229333761) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_e9565a7933ea1999
  have hBridge2 : q11EdgeS003G037082P08AtanP5 = N3.frac (24075957726204343152709635358312546987353133466606994791648449429585639038859866907126046680449) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_34a1f4734dc20697
  have hBridge3 : q11EdgeS003G037082P08AtanDown = N3.frac (-2742574017) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-2742574017 : Int) * (-2742574017 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7521712238723516289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G037082P08AtanDown * q11EdgeS003G037082P08AtanDown) = N3.frac (7521712238723516289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G037082P08AtanDown ^ 2) = (q11EdgeS003G037082P08AtanDown * q11EdgeS003G037082P08AtanDown) := pow_two q11EdgeS003G037082P08AtanDown
  have hBridge10 : (q11EdgeS003G037082P08AtanDown ^ 2) = N3.frac (7521712238723516289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (24075957726204343152709635358312546987353133466606994791648449429585639038859866907126046680449 : Int) * (7521712238723516289 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (181092425888181208768671811548668035372713574521853066119025600561334234751540786847470612420570263584341229333761 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G037082P08AtanP5 * (q11EdgeS003G037082P08AtanDown ^ 2)) = N3.frac (181092425888181208768671811548668035372713574521853066119025600561334234751540786847470612420570263584341229333761) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (181092425888181208768671811548668035372713574521853066119025600561334234751540786847470612420570263584341229333761 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (181092425888181208768671811548668035372713574521853066119025600561334234751540786847470612420570263584341229333761 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G037082P08AtanP5 * (q11EdgeS003G037082P08AtanDown ^ 2)) = q11EdgeS003G037082P08AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G037082P08AtanDown ^ 2) 5 q11EdgeS003G037082P08AtanP5 q11EdgeS003G037082P08AtanP6 q11EdgeS003G037082P08AtanP5_exact hBridge19
def q11EdgeS003G037082P08AtanSeries : QI := ⟨((-42850851570959178965995404749266469602044886199399307789634040032487794645887521011098995000103613955502197249676415192570119337552642207009708828552231823937 : Rat) / (5005 * 2 ^ 520)), ((-42850851555334827471663863631201193039206013192701045494452915075374439899269130001194339107967559761036366675277684223959756475180378561966273850016843781567 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS003G037082P08AtanShifted : QI := ⟨((755522138544773068624390449058566530436558429919028638681352033206467906087818518085351972266258753667836122288504390858508047097231660751736836650992058514362052926978462607 : Rat) / (477313995361328125 * 2 ^ 520)), ((151104427709252624579818708274515089217472610509188712828841624880042550801716460037520919311890298410891567873440967988604552971113153525093333912563536957379684574230045309 : Rat) / (95462799072265625 * 2 ^ 520))⟩
def q11EdgeS003G037082P08AtanPositive : QI := ⟨((363592749589869529419580594566938209825403674244854099568664649046015608180165798909336990636996087177701250482066878553844985150214226372842305464739017356919980308706532739 : Rat) / (95462799072265625 * 2 ^ 520)), ((1817963747950837701380797725144960059807531001067496490184601483144045658457274713297598152303675872348723352895080417007009737436434457815641926420026791253252226127996841073 : Rat) / (477313995361328125 * 2 ^ 520))⟩
def q11EdgeS003G037082P08AtanValue : QI := ⟨((1220065457219 : Rat) / 1099511627776), ((1220065457221 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_c4c394c1c7423be0 : q11EdgeS003G037082P08AtanSeries.lo = N3.frac (-42850851570959178965995404749266469602044886199399307789634040032487794645887521011098995000103613955502197249676415192570119337552642207009708828552231823937) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G037082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8e33730ab185887d : q11EdgeS003G037082P08AtanSeries.hi = N3.frac (-42850851555334827471663863631201193039206013192701045494452915075374439899269130001194339107967559761036366675277684223959756475180378561966273850016843781567) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G037082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G037082P08AtanSeries_exact : atser q11EdgeS003G037082P08AtanRatio = q11EdgeS003G037082P08AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G037082P08AtanRatio q11EdgeS003G037082P08AtanDown q11EdgeS003G037082P08AtanUp q11EdgeS003G037082P08AtanH0 q11EdgeS003G037082P08AtanP6 q11EdgeS003G037082P08AtanSeries
    q11EdgeS003G037082P08AtanDown_exact q11EdgeS003G037082P08AtanUp_exact q11EdgeS003G037082P08AtanH0_exact q11EdgeS003G037082P08AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G037082P08AtanDown = N3.frac (-2742574017) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G037082P08AtanUp = N3.frac (-42852719) (17179869184) := rfl
  have hBridge6 : q11EdgeS003G037082P08AtanH0 = N3.frac (994164141231911972038072080723035306733053790462118935215122544479172716696936429656841526034841982119184813000226217533277) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_f1a8950b895dbf67
  have hBridge7 : q11EdgeS003G037082P08AtanP6 = N3.frac (181092425888181208768671811548668035372713574521853066119025600561334234751540786847470612420570263584341229333761) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_e9565a7933ea1999
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-2742574017 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2742574016 rfl
  have hBridge11 : q11EdgeS003G037082P08AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (-2742574017 : Int) * (994164141231911972038072080723035306733053790462118935215122544479172716696936429656841526034841982119184813000226217533277 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (-2726568742375760145742847023364123205619698480784769814484701395959505890468319915477601795589786656860854865355424239328955333063709 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G037082P08AtanDown * q11EdgeS003G037082P08AtanH0) = N3.frac (-2726568742375760145742847023364123205619698480784769814484701395959505890468319915477601795589786656860854865355424239328955333063709) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS003G037082P08AtanDown) = N3.frac (2742574017) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-2742574017) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (2742574017 : Int) * (181092425888181208768671811548668035372713574521853066119025600561334234751540786847470612420570263584341229333761 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (496659381916423930556611873953697484771641160266827417829822641457335887082154212723608243795733481229255543632611139487937 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS003G037082P08AtanDown) * q11EdgeS003G037082P08AtanP6) = N3.frac (496659381916423930556611873953697484771641160266827417829822641457335887082154212723608243795733481229255543632611139487937) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (496659381916423930556611873953697484771641160266827417829822641457335887082154212723608243795733481229255543632611139487937 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (496659381916423930556611873953697484771641160266827417829822641457335887082154212723608243795733481229255543632611139487937 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS003G037082P08AtanDown) * q11EdgeS003G037082P08AtanP6) / (13 : Rat)) = N3.frac (496659381916423930556611873953697484771641160266827417829822641457335887082154212723608243795733481229255543632611139487937) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt33 : ((-2726568742375760145742847023364123205619698480784769814484701395959505890468319915477601795589786656860854865355424239328955333063709 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (496659381916423930556611873953697484771641160266827417829822641457335887082154212723608243795733481229255543632611139487937 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (-42850851570959178965995404749266469602044886199399307789634040032487794645887521011098995000103613955502197249676415192570119337552642207009708828552231823937 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS003G037082P08AtanDown * q11EdgeS003G037082P08AtanH0) - (((-q11EdgeS003G037082P08AtanDown) * q11EdgeS003G037082P08AtanP6) / (13 : Rat))) = N3.frac (-42850851570959178965995404749266469602044886199399307789634040032487794645887521011098995000103613955502197249676415192570119337552642207009708828552231823937) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt38 : ((-2726568742375760145742847023364123205619698480784769814484701395959505890468319915477601795589786656860854865355424239328955333063709 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (496659381916423930556611873953697484771641160266827417829822641457335887082154212723608243795733481229255543632611139487937 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (-42850851570959178965995404749266087174320810552972779198491095685424520482194115553987266036669691806869143990932618014222396622772095680241111717974826112447 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS003G037082P08AtanDown * q11EdgeS003G037082P08AtanH0) + (((-q11EdgeS003G037082P08AtanDown) * q11EdgeS003G037082P08AtanP6) / (13 : Rat))) = N3.frac (-42850851570959178965995404749266087174320810552972779198491095685424520482194115553987266036669691806869143990932618014222396622772095680241111717974826112447) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-42852719 : Int) * 1099511627776 - (-2742574017 : Int) * 17179869184) * (1099511627776 : Int) = (1 : Int) * 17179869184 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS003G037082P08AtanUp - q11EdgeS003G037082P08AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt48 : ((-42850851570959178965995404749266087174320810552972779198491095685424520482194115553987266036669691806869143990932618014222396622772095680241111717974826112447 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (-42850851555334827471663863631201193039206013192701045494452915075374439899269130001194339107967559761036366675277684223959756475180378561966273850016843781567 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS003G037082P08AtanDown * q11EdgeS003G037082P08AtanH0) + (((-q11EdgeS003G037082P08AtanDown) * q11EdgeS003G037082P08AtanP6) / (13 : Rat))) + (q11EdgeS003G037082P08AtanUp - q11EdgeS003G037082P08AtanDown)) = N3.frac (-42850851555334827471663863631201193039206013192701045494452915075374439899269130001194339107967559761036366675277684223959756475180378561966273850016843781567) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS003G037082P08AtanSeries.lo = N3.frac (-42850851570959178965995404749266469602044886199399307789634040032487794645887521011098995000103613955502197249676415192570119337552642207009708828552231823937) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c4c394c1c7423be0
  have hBridge53 : q11EdgeS003G037082P08AtanSeries.hi = N3.frac (-42850851555334827471663863631201193039206013192701045494452915075374439899269130001194339107967559761036366675277684223959756475180378561966273850016843781567) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8e33730ab185887d
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt56 : (-42850851570959178965995404749266469602044886199399307789634040032487794645887521011098995000103613955502197249676415192570119337552642207009708828552231823937 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (-42850851570959178965995404749266469602044886199399307789634040032487794645887521011098995000103613955502197249676415192570119337552642207009708828552231823937 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS003G037082P08AtanDown * q11EdgeS003G037082P08AtanH0) - (((-q11EdgeS003G037082P08AtanDown) * q11EdgeS003G037082P08AtanP6) / (13 : Rat))) = q11EdgeS003G037082P08AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt60 : (-42850851555334827471663863631201193039206013192701045494452915075374439899269130001194339107967559761036366675277684223959756475180378561966273850016843781567 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (-42850851555334827471663863631201193039206013192701045494452915075374439899269130001194339107967559761036366675277684223959756475180378561966273850016843781567 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS003G037082P08AtanDown * q11EdgeS003G037082P08AtanH0) + (((-q11EdgeS003G037082P08AtanDown) * q11EdgeS003G037082P08AtanP6) / (13 : Rat))) + (q11EdgeS003G037082P08AtanUp - q11EdgeS003G037082P08AtanDown)) = q11EdgeS003G037082P08AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_047bd17e16b73a19 : q11EdgeS003G037082P08AtanShifted.lo = N3.frac (755522138544773068624390449058566530436558429919028638681352033206467906087818518085351972266258753667836122288504390858508047097231660751736836650992058514362052926978462607) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G037082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_18cead800c793ec4 : q11EdgeS003G037082P08AtanShifted.hi = N3.frac (151104427709252624579818708274515089217472610509188712828841624880042550801716460037520919311890298410891567873440967988604552971113153525093333912563536957379684574230045309) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G037082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G037082P08AtanShifted_exact : atanS q11EdgeS003G037082P08AtanReduced = q11EdgeS003G037082P08AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G037082P08AtanReduced q11EdgeS003G037082P08AtanRatio q11EdgeS003G037082P08AtanIndex q11EdgeS003G037082P08AtanSeries q11EdgeS003G037082P08AtanShifted
    q11EdgeS003G037082P08AtanIndex_exact q11EdgeS003G037082P08AtanRatio_exact q11EdgeS003G037082P08AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G037082P08AtanSeries.lo = N3.frac (-42850851570959178965995404749266469602044886199399307789634040032487794645887521011098995000103613955502197249676415192570119337552642207009708828552231823937) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c4c394c1c7423be0
  have hBridge9 : q11EdgeS003G037082P08AtanSeries.hi = N3.frac (-42850851555334827471663863631201193039206013192701045494452915075374439899269130001194339107967559761036366675277684223959756475180378561966273850016843781567) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8e33730ab185887d
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt12 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((463647609000806116214 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (-42850851570959178965995404749266469602044886199399307789634040032487794645887521011098995000103613955502197249676415192570119337552642207009708828552231823937 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (755522138544773068624390449058566530436558429919028638681352033206467906087818518085351972266258753667836122288504390858508047097231660751736836650992058514362052926978462607 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS003G037082P08AtanSeries.lo) = N3.frac (755522138544773068624390449058566530436558429919028638681352033206467906087818518085351972266258753667836122288504390858508047097231660751736836650992058514362052926978462607) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt17 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt18 : ((463647609000806116215 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (-42850851555334827471663863631201193039206013192701045494452915075374439899269130001194339107967559761036366675277684223959756475180378561966273850016843781567 : Int) * 1000000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (151104427709252624579818708274515089217472610509188712828841624880042550801716460037520919311890298410891567873440967988604552971113153525093333912563536957379684574230045309 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS003G037082P08AtanSeries.hi) = N3.frac (151104427709252624579818708274515089217472610509188712828841624880042550801716460037520919311890298410891567873440967988604552971113153525093333912563536957379684574230045309) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G037082P08AtanShifted.lo = N3.frac (755522138544773068624390449058566530436558429919028638681352033206467906087818518085351972266258753667836122288504390858508047097231660751736836650992058514362052926978462607) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_047bd17e16b73a19
  have hBridge21 : q11EdgeS003G037082P08AtanShifted.hi = N3.frac (151104427709252624579818708274515089217472610509188712828841624880042550801716460037520919311890298410891567873440967988604552971113153525093333912563536957379684574230045309) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_18cead800c793ec4
  have hInt22 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (755522138544773068624390449058566530436558429919028638681352033206467906087818518085351972266258753667836122288504390858508047097231660751736836650992058514362052926978462607 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (755522138544773068624390449058566530436558429919028638681352033206467906087818518085351972266258753667836122288504390858508047097231660751736836650992058514362052926978462607 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS003G037082P08AtanSeries.lo) = q11EdgeS003G037082P08AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt27 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt28 : (151104427709252624579818708274515089217472610509188712828841624880042550801716460037520919311890298410891567873440967988604552971113153525093333912563536957379684574230045309 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (151104427709252624579818708274515089217472610509188712828841624880042550801716460037520919311890298410891567873440967988604552971113153525093333912563536957379684574230045309 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS003G037082P08AtanSeries.hi) = q11EdgeS003G037082P08AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G037082P08AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_941603c85088bcda : q11EdgeS003G037082P08AtanPositive.lo = N3.frac (363592749589869529419580594566938209825403674244854099568664649046015608180165798909336990636996087177701250482066878553844985150214226372842305464739017356919980308706532739) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G037082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_09b2f54b87b89413 : q11EdgeS003G037082P08AtanPositive.hi = N3.frac (1817963747950837701380797725144960059807531001067496490184601483144045658457274713297598152303675872348723352895080417007009737436434457815641926420026791253252226127996841073) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G037082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G037082P08AtanPositive_exact : atanP q11EdgeS003G037082P08AtanMagnitude = q11EdgeS003G037082P08AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G037082P08AtanMagnitude q11EdgeS003G037082P08AtanReduced q11EdgeS003G037082P08AtanShifted q11EdgeS003G037082P08AtanPositive
    q11EdgeS003G037082P08AtanReduced_exact q11EdgeS003G037082P08AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G037082P08AtanMagnitude = N3.frac (5397847442222334175751) (2682114490150000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (2682114490150000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2682114490149999999999 rfl
  have hInt7 : (1 : Int) * 2682114490150000000000 < (5397847442222334175751 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2715732952072334175750 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G037082P08AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G037082P08AtanShifted.lo = N3.frac (755522138544773068624390449058566530436558429919028638681352033206467906087818518085351972266258753667836122288504390858508047097231660751736836650992058514362052926978462607) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_047bd17e16b73a19
  have hBridge24 : q11EdgeS003G037082P08AtanShifted.hi = N3.frac (151104427709252624579818708274515089217472610509188712828841624880042550801716460037520919311890298410891567873440967988604552971113153525093333912563536957379684574230045309) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_18cead800c793ec4
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt32 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) - (151104427709252624579818708274515089217472610509188712828841624880042550801716460037520919311890298410891567873440967988604552971113153525093333912563536957379684574230045309 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (363592749589869529419580594566938209825403674244854099568664649046015608180165798909336990636996087177701250482066878553844985150214226372842305464739017356919980308706532739 : Int) * 100000000000000000000 * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G037082P08AtanShifted.hi) = N3.frac (363592749589869529419580594566938209825403674244854099568664649046015608180165798909336990636996087177701250482066878553844985150214226372842305464739017356919980308706532739) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt42 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt43 : ((314159265358979323847 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) - (755522138544773068624390449058566530436558429919028638681352033206467906087818518085351972266258753667836122288504390858508047097231660751736836650992058514362052926978462607 : Int) * 200000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (1817963747950837701380797725144960059807531001067496490184601483144045658457274713297598152303675872348723352895080417007009737436434457815641926420026791253252226127996841073 : Int) * 200000000000000000000 * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G037082P08AtanShifted.lo) = N3.frac (1817963747950837701380797725144960059807531001067496490184601483144045658457274713297598152303675872348723352895080417007009737436434457815641926420026791253252226127996841073) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G037082P08AtanPositive.lo = N3.frac (363592749589869529419580594566938209825403674244854099568664649046015608180165798909336990636996087177701250482066878553844985150214226372842305464739017356919980308706532739) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_941603c85088bcda
  have hBridge46 : q11EdgeS003G037082P08AtanPositive.hi = N3.frac (1817963747950837701380797725144960059807531001067496490184601483144045658457274713297598152303675872348723352895080417007009737436434457815641926420026791253252226127996841073) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_09b2f54b87b89413
  have hInt47 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (363592749589869529419580594566938209825403674244854099568664649046015608180165798909336990636996087177701250482066878553844985150214226372842305464739017356919980308706532739 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (363592749589869529419580594566938209825403674244854099568664649046015608180165798909336990636996087177701250482066878553844985150214226372842305464739017356919980308706532739 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G037082P08AtanShifted.hi) = q11EdgeS003G037082P08AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt52 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt53 : (1817963747950837701380797725144960059807531001067496490184601483144045658457274713297598152303675872348723352895080417007009737436434457815641926420026791253252226127996841073 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (1817963747950837701380797725144960059807531001067496490184601483144045658457274713297598152303675872348723352895080417007009737436434457815641926420026791253252226127996841073 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G037082P08AtanShifted.lo) = q11EdgeS003G037082P08AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G037082P08AtanValue_exact : atanI q11EdgeS003G037082P08AtanArgument = q11EdgeS003G037082P08AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G037082P08AtanArgument q11EdgeS003G037082P08AtanMagnitude q11EdgeS003G037082P08AtanPositive q11EdgeS003G037082P08AtanValue
    q11EdgeS003G037082P08AtanMagnitude_exact q11EdgeS003G037082P08AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G037082P08AtanArgument = N3.frac (5397847442222334175751) (2682114490150000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (2682114490150000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2682114490149999999999 rfl
  have hInt7 : (0 : Int) * 2682114490150000000000 ≤ (5397847442222334175751 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5397847442222334175751 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G037082P08AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G037082P08AtanPositive.lo = N3.frac (363592749589869529419580594566938209825403674244854099568664649046015608180165798909336990636996087177701250482066878553844985150214226372842305464739017356919980308706532739) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_941603c85088bcda
  have hBridge10 : q11EdgeS003G037082P08AtanPositive.hi = N3.frac (1817963747950837701380797725144960059807531001067496490184601483144045658457274713297598152303675872348723352895080417007009737436434457815641926420026791253252226127996841073) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_09b2f54b87b89413
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1220065457219 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) ≤ (363592749589869529419580594566938209825403674244854099568664649046015608180165798909336990636996087177701250482066878553844985150214226372842305464739017356919980308706532739 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 322415792982611522159603055468889685086990244657563990954115340624299969198121360028831814644977684168882479343053723103447593165233635330693803902579792603786796942925758464 rfl
  have hInt13 : (363592749589869529419580594566938209825403674244854099568664649046015608180165798909336990636996087177701250482066878553844985150214226372842305464739017356919980308706532739 : Int) * 1099511627776 < ((1220065457219 : Int)+1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 5250606867792279028717233183552990049895624151346794473162125322123023821986562914983521596845321961921277738115040004575054215009492513944381709116744996213203057074241535 rfl
  have hBridge14 : (rdn q11EdgeS003G037082P08AtanPositive.lo) = N3.frac (1220065457219) 1099511627776 := root129_rdn_cert (1220065457219 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt16 : ((1220065457221 : Int)-1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) < (1817963747950837701380797725144960059807531001067496490184601483144045658457274713297598152303675872348723352895080417007009737436434457815641926420026791253252226127996841073 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1612078975721248110808630367861806170802488405435010712945723199429652665692924234905510367971857010524453378940552780560581199755454563407269902218906843889444454360204443647 rfl
  have hInt17 : (1817963747950837701380797725144960059807531001067496490184601483144045658457274713297598152303675872348723352895080417007009737436434457815641926420026791253252226127996841073 : Int) * 1099511627776 ≤ (1220065457221 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 26253023530770895132971075400407204881940938609543214190664130302462299407615379813566313237258020129565406465291034979532037145761075815921025839575844110555545639795556352 rfl
  have hBridge18 : (rup q11EdgeS003G037082P08AtanPositive.hi) = N3.frac (1220065457221) 1099511627776 := root129_rup_cert (1220065457221 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G037082P08AtanValue.lo = N3.frac (1220065457219) (1099511627776) := rfl
  have hBridge20 : q11EdgeS003G037082P08AtanValue.hi = N3.frac (1220065457221) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1220065457219 : Int) * 1099511627776 = (1220065457219 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G037082P08AtanPositive.lo) = q11EdgeS003G037082P08AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1220065457221 : Int) * 1099511627776 = (1220065457221 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G037082P08AtanPositive.hi) = q11EdgeS003G037082P08AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G037082P08 : EV := ⟨⟨((-177318681847 : Rat) / 549755813888), ((-354637363681 : Rat) / 1099511627776)⟩, ⟨((293508576557 : Rat) / 2199023255552), ((293508576577 : Rat) / 2199023255552)⟩, ⟨((1220065457219 : Rat) / 1099511627776), ((1220065457221 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS003G037082P08AtU_exact : edge q11EdgeS003G037082P08U q11EdgeS003G037082Y = q11EdgeS003G037082P08 := by
  refine q11Edge082_exact q11EdgeS003G037082P08U q11EdgeS003G037082Y q11EdgeS003G037082P08LogArgument q11EdgeS003G037082P08AtanArgument q11EdgeS003G037082P08LogValue q11EdgeS003G037082P08AtanValue q11EdgeS003G037082P08
    q11EdgeS003G037082P08LogArgument_exact q11EdgeS003G037082P08AtanArgument_exact q11EdgeS003G037082P08LogValue_exact q11EdgeS003G037082P08AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G037082P08U = N3.frac (5397847442222334175751) (5274355490485406245000) := rfl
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
  have hInt18 : (0 : Int) * 5274355490485406245000 ≤ (5397847442222334175751 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5397847442222334175751 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G037082P08U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1054871098097081249 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1054871098097081248 rfl
  have hInt22 : (0 : Int) * 1054871098097081249 ≤ (536422898030000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 536422898030000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G037082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G037082P08LogValue.lo = N3.frac (293508576557) (1099511627776) := rfl
  have hBridge25 : q11EdgeS003G037082P08LogValue.hi = N3.frac (293508576577) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (293508576557 : Int) * (2199023255552 : Int) = (293508576557 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G037082P08LogValue.lo) = N3.frac (293508576557) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (293508576577 : Int) * (2199023255552 : Int) = (293508576577 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G037082P08LogValue.hi) = N3.frac (293508576577) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G037082P08AtanValue.lo = N3.frac (1220065457219) (1099511627776) := rfl
  have hBridge37 : q11EdgeS003G037082P08AtanValue.hi = N3.frac (1220065457221) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((293508576557 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1905514678995 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G037082P08LogValue.lo) - (1 : Rat)) = N3.frac (-1905514678995) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5274355490485406245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2319686076325156760325034344448000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (5397847442222334175751 : Int) * (-1905514678995 : Int) * (2319686076325156760325034344448000 : Int) = (-2057135507226054583265156935610049 : Int) * 5274355490485406245000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS003G037082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G037082P08LogValue.lo) - (1 : Rat))) = N3.frac (-2057135507226054583265156935610049) (2319686076325156760325034344448000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1054871098097081249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (9061273735645143595019665408 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (536422898030000000 : Int) * (1220065457219 : Int) * (9061273735645143595019665408 : Int) = (5113055065216507534207578125 : Int) * 1054871098097081249 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS003G037082Y * q11EdgeS003G037082P08AtanValue.lo) = N3.frac (5113055065216507534207578125) (9061273735645143595019665408) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2319686076325156760325034344448000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (9061273735645143595019665408 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (2319686076325156760325034344448000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-2057135507226054583265156935610049 : Int) * 9061273735645143595019665408 + (5113055065216507534207578125 : Int) * 2319686076325156760325034344448000) * (2319686076325156760325034344448000 : Int) = (-748193410530628654508016935610049 : Int) * 2319686076325156760325034344448000 * 9061273735645143595019665408 := rfl
  have hBridge57 : ((q11EdgeS003G037082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G037082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS003G037082Y * q11EdgeS003G037082P08AtanValue.lo)) = N3.frac (-748193410530628654508016935610049) (2319686076325156760325034344448000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((293508576577 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1905514678975 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G037082P08LogValue.hi) - (1 : Rat)) = N3.frac (-1905514678975) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5274355490485406245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (463937215265031352065006868889600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (5397847442222334175751 : Int) * (-1905514678975 : Int) * (463937215265031352065006868889600 : Int) = (-411427101440892638699253519781409 : Int) * 5274355490485406245000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS003G037082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G037082P08LogValue.hi) - (1 : Rat))) = N3.frac (-411427101440892638699253519781409) (463937215265031352065006868889600) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1054871098097081249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (9061273735645143595019665408 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (536422898030000000 : Int) * (1220065457221 : Int) * (9061273735645143595019665408 : Int) = (5113055065224889141989296875 : Int) * 1054871098097081249 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS003G037082Y * q11EdgeS003G037082P08AtanValue.hi) = N3.frac (5113055065224889141989296875) (9061273735645143595019665408) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (463937215265031352065006868889600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (9061273735645143595019665408 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (463937215265031352065006868889600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-411427101440892638699253519781409 : Int) * 9061273735645143595019665408 + (5113055065224889141989296875 : Int) * 463937215265031352065006868889600) * (463937215265031352065006868889600 : Int) = (-149638682101378314629401519781409 : Int) * 463937215265031352065006868889600 * 9061273735645143595019665408 := rfl
  have hBridge77 : ((q11EdgeS003G037082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G037082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS003G037082Y * q11EdgeS003G037082P08AtanValue.hi)) = N3.frac (-149638682101378314629401519781409) (463937215265031352065006868889600) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2319686076325156760325034344448000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-354637363694 : Int) * 2319686076325156760325034344448000 ≤ (-748193410530628654508016935610049 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1823929190253573150665890097790976 rfl
  have hInt80 : (-748193410530628654508016935610049 : Int) * 1099511627776 < ((-354637363694 : Int)+1) * 2319686076325156760325034344448000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 495756886071583609659144246657023 rfl
  have hBridge81 : (rdn ((q11EdgeS003G037082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G037082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS003G037082Y * q11EdgeS003G037082P08AtanValue.lo))) = N3.frac (-354637363694) 1099511627776 := root129_rdn_cert (-354637363694 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (463937215265031352065006868889600 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-354637363681 : Int)-1) * 463937215265031352065006868889600 < (-149638682101378314629401519781409 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17378648049283464683893414690815 rfl
  have hInt84 : (-149638682101378314629401519781409 : Int) * 1099511627776 ≤ (-354637363681 : Int) * 463937215265031352065006868889600 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 446558567215747887381113454198784 rfl
  have hBridge85 : (rup ((q11EdgeS003G037082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G037082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS003G037082Y * q11EdgeS003G037082P08AtanValue.hi))) = N3.frac (-354637363681) 1099511627776 := root129_rup_cert (-354637363681 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G037082P08.g.lo = N3.frac (-177318681847) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-354637363694 : Int) * 549755813888 = (-177318681847 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G037082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G037082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS003G037082Y * q11EdgeS003G037082P08AtanValue.lo))) = q11EdgeS003G037082P08.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G037082P08.g.hi = N3.frac (-354637363681) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-354637363681 : Int) * 1099511627776 = (-354637363681 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G037082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G037082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS003G037082Y * q11EdgeS003G037082P08AtanValue.hi))) = q11EdgeS003G037082P08.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G037082P08.l.lo = N3.frac (293508576557) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (293508576557 : Int) * 2199023255552 = (293508576557 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G037082P08LogValue.lo) = q11EdgeS003G037082P08.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G037082P08.l.hi = N3.frac (293508576577) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (293508576577 : Int) * 2199023255552 = (293508576577 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G037082P08LogValue.hi) = q11EdgeS003G037082P08.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G037082P08.a.lo = N3.frac (1220065457219) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1220065457219 : Int) * 1099511627776 = (1220065457219 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS003G037082P08AtanValue.lo = q11EdgeS003G037082P08.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G037082P08.a.hi = N3.frac (1220065457221) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1220065457221 : Int) * 1099511627776 = (1220065457221 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS003G037082P08AtanValue.hi = q11EdgeS003G037082P08.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G037082P08_exact : edge (q11EdgeS003G037082X - pinnedEdge 8) q11EdgeS003G037082Y = q11EdgeS003G037082P08 := by
  rw [q11EdgeS003G037082P08U_exact]
  exact q11EdgeS003G037082P08AtU_exact

end Li2Lean.P0.Q11Data
end
