/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S004G038.Coordinates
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
def q11EdgeS004G038082F01U : Rat := ((892503798483310540981 : Rat) / 282400206314498845000)
def q11EdgeS004G038082F01LogArgument : Rat := ((882986014693910469724443370699346880442361 : Rat) / 79749876526471513328433663506334025000000)
def q11EdgeS004G038082F01AtanArgument : Rat := ((892503798483310540981 : Rat) / 293977863770000000000)
theorem q11EdgeS004G038082F01U_exact : q11EdgeS004G038082X + frequencyEdge 1 = q11EdgeS004G038082F01U := by
  have hBridge1 : q11EdgeS004G038082X = N3.frac (468903489011562273481) (282400206314498845000) := rfl
  have hBridge2 : frequencyEdge 1 = N3.frac (3) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (282400206314498845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (282400206314498845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((468903489011562273481 : Int) * 2 + (3 : Int) * 282400206314498845000) * (282400206314498845000 : Int) = (892503798483310540981 : Int) * 282400206314498845000 * 2 := rfl
  have hBridge7 : (q11EdgeS004G038082X + frequencyEdge 1) = N3.frac (892503798483310540981) (282400206314498845000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G038082F01U = N3.frac (892503798483310540981) (282400206314498845000) := rfl
  have hInt9 : (282400206314498845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (282400206314498845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (892503798483310540981 : Int) * 282400206314498845000 = (892503798483310540981 : Int) * 282400206314498845000 := rfl
  have hBridge12 : (q11EdgeS004G038082X + frequencyEdge 1) = q11EdgeS004G038082F01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G038082F01LogArgument_exact : q11EdgeS004G038082F01U ^ 2 + q11EdgeS004G038082Y ^ 2 = q11EdgeS004G038082F01LogArgument := by
  have hBridge1 : q11EdgeS004G038082F01U = N3.frac (892503798483310540981) (282400206314498845000) := rfl
  have hInt2 : (282400206314498845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (282400206314498845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (79749876526471513328433663506334025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (892503798483310540981 : Int) * (892503798483310540981 : Int) * (79749876526471513328433663506334025000000 : Int) = (796563030307137791111543370699346880442361 : Int) * 282400206314498845000 * 282400206314498845000 := rfl
  have hBridge6 : (q11EdgeS004G038082F01U * q11EdgeS004G038082F01U) = N3.frac (796563030307137791111543370699346880442361) (79749876526471513328433663506334025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G038082F01U ^ 2) = (q11EdgeS004G038082F01U * q11EdgeS004G038082F01U) := pow_two q11EdgeS004G038082F01U
  have hBridge8 : (q11EdgeS004G038082F01U ^ 2) = N3.frac (796563030307137791111543370699346880442361) (79749876526471513328433663506334025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G038082Y = N3.frac (58795572754000000) (56480041262899769) := rfl
  have hInt10 : (56480041262899769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (56480041262899769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3189995061058860533137346540253361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (58795572754000000 : Int) * (58795572754000000 : Int) * (3189995061058860533137346540253361 : Int) = (3456919375470907144516000000000000 : Int) * 56480041262899769 * 56480041262899769 := rfl
  have hBridge14 : (q11EdgeS004G038082Y * q11EdgeS004G038082Y) = N3.frac (3456919375470907144516000000000000) (3189995061058860533137346540253361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G038082Y ^ 2) = (q11EdgeS004G038082Y * q11EdgeS004G038082Y) := pow_two q11EdgeS004G038082Y
  have hBridge16 : (q11EdgeS004G038082Y ^ 2) = N3.frac (3456919375470907144516000000000000) (3189995061058860533137346540253361) := hBridge15.trans hBridge14
  have hInt17 : (79749876526471513328433663506334025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3189995061058860533137346540253361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (79749876526471513328433663506334025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((796563030307137791111543370699346880442361 : Int) * 3189995061058860533137346540253361 + (3456919375470907144516000000000000 : Int) * 79749876526471513328433663506334025000000) * (79749876526471513328433663506334025000000 : Int) = (882986014693910469724443370699346880442361 : Int) * 79749876526471513328433663506334025000000 * 3189995061058860533137346540253361 := rfl
  have hBridge21 : ((q11EdgeS004G038082F01U ^ 2) + (q11EdgeS004G038082Y ^ 2)) = N3.frac (882986014693910469724443370699346880442361) (79749876526471513328433663506334025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G038082F01LogArgument = N3.frac (882986014693910469724443370699346880442361) (79749876526471513328433663506334025000000) := rfl
  have hInt23 : (79749876526471513328433663506334025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (79749876526471513328433663506334025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (882986014693910469724443370699346880442361 : Int) * 79749876526471513328433663506334025000000 = (882986014693910469724443370699346880442361 : Int) * 79749876526471513328433663506334025000000 := rfl
  have hBridge26 : ((q11EdgeS004G038082F01U ^ 2) + (q11EdgeS004G038082Y ^ 2)) = q11EdgeS004G038082F01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G038082F01AtanArgument_exact : q11EdgeS004G038082F01U / q11EdgeS004G038082Y = q11EdgeS004G038082F01AtanArgument := by
  have hBridge1 : q11EdgeS004G038082F01U = N3.frac (892503798483310540981) (282400206314498845000) := rfl
  have hBridge2 : q11EdgeS004G038082Y = N3.frac (58795572754000000) (56480041262899769) := rfl
  have hInt3 : (282400206314498845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (56480041262899769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (293977863770000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (58795572754000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (892503798483310540981 : Int) * 56480041262899769 * (293977863770000000000 : Int) = (892503798483310540981 : Int) * 282400206314498845000 * (58795572754000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G038082F01U / q11EdgeS004G038082Y) = N3.frac (892503798483310540981) (293977863770000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G038082F01AtanArgument = N3.frac (892503798483310540981) (293977863770000000000) := rfl
  have hInt10 : (293977863770000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (293977863770000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (892503798483310540981 : Int) * 293977863770000000000 = (892503798483310540981 : Int) * 293977863770000000000 := rfl
  have hBridge13 : (q11EdgeS004G038082F01U / q11EdgeS004G038082Y) = q11EdgeS004G038082F01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G038082F01LogK : Int := 4
def q11EdgeS004G038082F01LogDown : Rat := ((760858066969 : Rat) / 1099511627776)
def q11EdgeS004G038082F01LogUp : Rat := ((380429033485 : Rat) / 549755813888)
def q11EdgeS004G038082F01LogY : Rat := ((-338653560807 : Rat) / 1860369694745)
theorem q11EdgeS004G038082F01LogK_exact : logRed q11EdgeS004G038082F01LogArgument = q11EdgeS004G038082F01LogK := by
  have hBridge1 : q11EdgeS004G038082F01LogArgument = N3.frac (882986014693910469724443370699346880442361) (79749876526471513328433663506334025000000) := rfl
  have hInt2 : (79749876526471513328433663506334025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (26205267973820077388189138232371523231241 : Int) * 882986014693910469724443370699346880442361 + (-290143209494610646297940708908435065985927 : Int) * 79749876526471513328433663506334025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G038082F01LogArgument.num = (882986014693910469724443370699346880442361 : Int) ∧ q11EdgeS004G038082F01LogArgument.den = (79749876526471513328433663506334025000000 : Nat) := N3.canonical hInt2 (26205267973820077388189138232371523231241) (-290143209494610646297940708908435065985927) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 139 ≤ 882986014693910469724443370699346880442361 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (882986014693910469724443370699346880442361 : Nat) < 2 ^ (139 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 882986014693910469724443370699346880442361 = 139 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 135 ≤ 79749876526471513328433663506334025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (79749876526471513328433663506334025000000 : Nat) < 2 ^ (135 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 79749876526471513328433663506334025000000 = 135 := N3.log2 hInt8 hInt9
  have hBridge11 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt12 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt13 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge14 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (4 : Int) = (16 : Rat) := hBridge14
  have hBridge16 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge15.trans hBridge11
  have hInt17 : (79749876526471513328433663506334025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1275998024423544213254938616101344400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (882986014693910469724443370699346880442361 : Int) * 1 * (1275998024423544213254938616101344400000000 : Int) = (882986014693910469724443370699346880442361 : Int) * 79749876526471513328433663506334025000000 * (16 : Int) := rfl
  have hBridge22 : (q11EdgeS004G038082F01LogArgument / pow2z (4 : Int)) = N3.frac (882986014693910469724443370699346880442361) (1275998024423544213254938616101344400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (1275998024423544213254938616101344400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1275998024423544213254938616101344399999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (882986014693910469724443370699346880442361 : Int) * 3 ≤ (4 : Int) * 1275998024423544213254938616101344400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2455034053612445443846424352307336958672917 rfl
  have hBridge42 : (q11EdgeS004G038082F01LogArgument / pow2z (4 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (1275998024423544213254938616101344400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1275998024423544213254938616101344399999999 rfl
  have hInt45 : (2 : Int) * 1275998024423544213254938616101344400000000 ≤ (882986014693910469724443370699346880442361 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 96961995234642982663452879895351841327083 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G038082F01LogArgument / pow2z (4 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (139 : Int) - 135 = 4 := rfl
  have he : (Nat.log2 q11EdgeS004G038082F01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G038082F01LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 882986014693910469724443370699346880442361 : Int) - (Nat.log2 79749876526471513328433663506334025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G038082F01LogArgument (4) he hBridge42 hBridge46
theorem q11EdgeS004G038082F01LogDown_exact : rdn (q11EdgeS004G038082F01LogArgument / pow2z q11EdgeS004G038082F01LogK) = q11EdgeS004G038082F01LogDown := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G038082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS004G038082F01LogK]
  have hBridge8 : pow2z q11EdgeS004G038082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G038082F01LogArgument = N3.frac (882986014693910469724443370699346880442361) (79749876526471513328433663506334025000000) := rfl
  have hInt10 : (79749876526471513328433663506334025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1275998024423544213254938616101344400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (882986014693910469724443370699346880442361 : Int) * 1 * (1275998024423544213254938616101344400000000 : Int) = (882986014693910469724443370699346880442361 : Int) * 79749876526471513328433663506334025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS004G038082F01LogArgument / pow2z q11EdgeS004G038082F01LogK) = N3.frac (882986014693910469724443370699346880442361) (1275998024423544213254938616101344400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1275998024423544213254938616101344400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (760858066969 : Int) * 1275998024423544213254938616101344400000000 ≤ (882986014693910469724443370699346880442361 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 383854332472993653550192829114878454619136 rfl
  have hInt18 : (882986014693910469724443370699346880442361 : Int) * 1099511627776 < ((760858066969 : Int)+1) * 1275998024423544213254938616101344400000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 892143691950550559704745786986465945380863 rfl
  have hBridge19 : (rdn (q11EdgeS004G038082F01LogArgument / pow2z q11EdgeS004G038082F01LogK)) = N3.frac (760858066969) 1099511627776 := root129_rdn_cert (760858066969 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G038082F01LogDown = N3.frac (760858066969) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (760858066969 : Int) * 1099511627776 = (760858066969 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G038082F01LogArgument / pow2z q11EdgeS004G038082F01LogK)) = q11EdgeS004G038082F01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G038082F01LogUp_exact : rup (q11EdgeS004G038082F01LogArgument / pow2z q11EdgeS004G038082F01LogK) = q11EdgeS004G038082F01LogUp := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G038082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS004G038082F01LogK]
  have hBridge8 : pow2z q11EdgeS004G038082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G038082F01LogArgument = N3.frac (882986014693910469724443370699346880442361) (79749876526471513328433663506334025000000) := rfl
  have hInt10 : (79749876526471513328433663506334025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1275998024423544213254938616101344400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (882986014693910469724443370699346880442361 : Int) * 1 * (1275998024423544213254938616101344400000000 : Int) = (882986014693910469724443370699346880442361 : Int) * 79749876526471513328433663506334025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS004G038082F01LogArgument / pow2z q11EdgeS004G038082F01LogK) = N3.frac (882986014693910469724443370699346880442361) (1275998024423544213254938616101344400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1275998024423544213254938616101344400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((760858066970 : Int)-1) * 1275998024423544213254938616101344400000000 < (882986014693910469724443370699346880442361 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 383854332472993653550192829114878454619135 rfl
  have hInt18 : (882986014693910469724443370699346880442361 : Int) * 1099511627776 ≤ (760858066970 : Int) * 1275998024423544213254938616101344400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 892143691950550559704745786986465945380864 rfl
  have hBridge19 : (rup (q11EdgeS004G038082F01LogArgument / pow2z q11EdgeS004G038082F01LogK)) = N3.frac (760858066970) 1099511627776 := root129_rup_cert (760858066970 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G038082F01LogUp = N3.frac (380429033485) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (760858066970 : Int) * 549755813888 = (380429033485 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G038082F01LogArgument / pow2z q11EdgeS004G038082F01LogK)) = q11EdgeS004G038082F01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G038082F01LogY_exact : logCoordinate q11EdgeS004G038082F01LogDown = q11EdgeS004G038082F01LogY := by
  have hBridge1 : q11EdgeS004G038082F01LogDown = N3.frac (760858066969) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((760858066969 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-338653560807 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS004G038082F01LogDown - (1 : Rat)) = N3.frac (-338653560807) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((760858066969 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1860369694745 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS004G038082F01LogDown + (1 : Rat)) = N3.frac (1860369694745) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1860369694745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1860369694745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-338653560807 : Int) * 1099511627776 * (1860369694745 : Int) = (-338653560807 : Int) * 1099511627776 * (1860369694745 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G038082F01LogDown - (1 : Rat)) / (q11EdgeS004G038082F01LogDown + (1 : Rat))) = N3.frac (-338653560807) (1860369694745) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G038082F01LogDown = ((q11EdgeS004G038082F01LogDown - (1 : Rat)) / (q11EdgeS004G038082F01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G038082F01LogDown = N3.frac (-338653560807) (1860369694745) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G038082F01LogY = N3.frac (-338653560807) (1860369694745) := rfl
  have hInt23 : (1860369694745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1860369694745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-338653560807 : Int) * 1860369694745 = (-338653560807 : Int) * 1860369694745 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G038082F01LogDown = q11EdgeS004G038082F01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G038082F01LogH0 : Rat := ((38667907499971146154737787907800260596283025406424615132971241957735815993998831586674860502061497540179204541098374090415068 : Rat) / 38236953945586750664791522081763563247557353897502263157805852220239490091569961593892170283881828480759746332955772236328125)
def q11EdgeS004G038082F01LogH1 : Rat := ((11273023930368256224277167973652077227289119745901635590794369776979997090143111737272112815366805421 : Rat) / 33144084699201595524507154025894268445714877002278567095905402592939661961114824647074163785402734375)
def q11EdgeS004G038082F01LogH2 : Rat := ((653945665399775368811396873679529505551602035173390856172283269792108537568 : Rat) / 3192171845391930718751355840286075947945599807824820491965492736013166828125)
def q11EdgeS004G038082F01LogH3 : Rat := ((135249852985383459570954303884113476144878140766807 : Rat) / 922333005994133490398468152291397754707173692798125)
def q11EdgeS004G038082F01LogH4 : Rat := ((39102905520606993305186516 : Rat) / 342636564711434843580887475)
def q11EdgeS004G038082F01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G038082F01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G038082F01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G038082F01LogP1 : Rat := ((114686234247260446491249 : Rat) / 3460975401125604480615025)
def q11EdgeS004G038082F01LogP2 : Rat := ((13152932325817494911617451931583809915433580001 : Rat) / 11978350727196538836343742237550620191002255750625)
def q11EdgeS004G038082F01LogP3 : Rat := ((1508460277757069382278384369284153118397071737460350545570771187911249 : Rat) / 41456777212882217126640984938780207116176620880841824570980425143028140625)
def q11EdgeS004G038082F01LogP4 : Rat := ((172999628767534816122740701020645189311818718010786026549241405187079427694247011447267160001 : Rat) / 143480886143729850755442225220321508423008125550989467947642435467271263900929976827160882187890625)
def q11EdgeS004G038082F01LogP5 : Rat := ((19840675949522594976880596346037320374587171812050678655493331456988100585640756994493809632379659823459165529331249 : Rat) / 496583817475152606036253533529396925292952648019509911140335743119993377812596903816781432258205564685191510817607431640625)
def q11EdgeS004G038082F01LogP6 : Rat := ((2275452409570934909772895203189062298277646282694846916964566141373743563893484049019995957882142790083016764715287526511028316595500740001 : Rat) / 1718664376878550250688310512089055686558513128427272679529809640411179233031382408274612246781906597619125263973757439420162062501580260644775390625)
theorem q11EdgeS004G038082F01LogH6_exact : hsum (q11EdgeS004G038082F01LogY ^ 2) 6 0 = q11EdgeS004G038082F01LogH6 := by
  have hBridge1 : q11EdgeS004G038082F01LogY = N3.frac (-338653560807) (1860369694745) := rfl
  have hInt2 : (1860369694745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1860369694745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3460975401125604480615025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-338653560807 : Int) * (-338653560807 : Int) * (3460975401125604480615025 : Int) = (114686234247260446491249 : Int) * 1860369694745 * 1860369694745 := rfl
  have hBridge6 : (q11EdgeS004G038082F01LogY * q11EdgeS004G038082F01LogY) = N3.frac (114686234247260446491249) (3460975401125604480615025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G038082F01LogY ^ 2) = (q11EdgeS004G038082F01LogY * q11EdgeS004G038082F01LogY) := pow_two q11EdgeS004G038082F01LogY
  have hBridge8 : (q11EdgeS004G038082F01LogY ^ 2) = N3.frac (114686234247260446491249) (3460975401125604480615025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G038082F01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G038082F01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G038082F01LogH5_exact : hsum (q11EdgeS004G038082F01LogY ^ 2) 5 1 = q11EdgeS004G038082F01LogH5 := by
  have hBridge1 : q11EdgeS004G038082F01LogY = N3.frac (-338653560807) (1860369694745) := rfl
  have hInt2 : (1860369694745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1860369694745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3460975401125604480615025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-338653560807 : Int) * (-338653560807 : Int) * (3460975401125604480615025 : Int) = (114686234247260446491249 : Int) * 1860369694745 * 1860369694745 := rfl
  have hBridge6 : (q11EdgeS004G038082F01LogY * q11EdgeS004G038082F01LogY) = N3.frac (114686234247260446491249) (3460975401125604480615025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G038082F01LogY ^ 2) = (q11EdgeS004G038082F01LogY * q11EdgeS004G038082F01LogY) := pow_two q11EdgeS004G038082F01LogY
  have hBridge8 : (q11EdgeS004G038082F01LogY ^ 2) = N3.frac (114686234247260446491249) (3460975401125604480615025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G038082F01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G038082F01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3460975401125604480615025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (114686234247260446491249 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3460975401125604480615025 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G038082F01LogY ^ 2) * q11EdgeS004G038082F01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G038082F01LogY ^ 2) * q11EdgeS004G038082F01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G038082F01LogY ^ 2) * q11EdgeS004G038082F01LogH6)) = q11EdgeS004G038082F01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G038082F01LogY ^ 2) 5 0 q11EdgeS004G038082F01LogH6 q11EdgeS004G038082F01LogH5 q11EdgeS004G038082F01LogH6_exact hBridge32
theorem q11EdgeS004G038082F01LogH4_exact : hsum (q11EdgeS004G038082F01LogY ^ 2) 4 2 = q11EdgeS004G038082F01LogH4 := by
  have hBridge1 : q11EdgeS004G038082F01LogY = N3.frac (-338653560807) (1860369694745) := rfl
  have hInt2 : (1860369694745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1860369694745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3460975401125604480615025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-338653560807 : Int) * (-338653560807 : Int) * (3460975401125604480615025 : Int) = (114686234247260446491249 : Int) * 1860369694745 * 1860369694745 := rfl
  have hBridge6 : (q11EdgeS004G038082F01LogY * q11EdgeS004G038082F01LogY) = N3.frac (114686234247260446491249) (3460975401125604480615025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G038082F01LogY ^ 2) = (q11EdgeS004G038082F01LogY * q11EdgeS004G038082F01LogY) := pow_two q11EdgeS004G038082F01LogY
  have hBridge8 : (q11EdgeS004G038082F01LogY ^ 2) = N3.frac (114686234247260446491249) (3460975401125604480615025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G038082F01LogH4 = N3.frac (39102905520606993305186516) (342636564711434843580887475) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G038082F01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3460975401125604480615025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (38070729412381649286765275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (114686234247260446491249 : Int) * (1 : Int) * (38070729412381649286765275 : Int) = (114686234247260446491249 : Int) * 3460975401125604480615025 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G038082F01LogY ^ 2) * q11EdgeS004G038082F01LogH5) = N3.frac (114686234247260446491249) (38070729412381649286765275) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (38070729412381649286765275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (342636564711434843580887475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 38070729412381649286765275 + (114686234247260446491249 : Int) * 9) * (342636564711434843580887475 : Int) = (39102905520606993305186516 : Int) * 9 * 38070729412381649286765275 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G038082F01LogY ^ 2) * q11EdgeS004G038082F01LogH5)) = N3.frac (39102905520606993305186516) (342636564711434843580887475) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (342636564711434843580887475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (342636564711434843580887475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (39102905520606993305186516 : Int) * 342636564711434843580887475 = (39102905520606993305186516 : Int) * 342636564711434843580887475 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G038082F01LogY ^ 2) * q11EdgeS004G038082F01LogH5)) = q11EdgeS004G038082F01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G038082F01LogY ^ 2) 4 1 q11EdgeS004G038082F01LogH5 q11EdgeS004G038082F01LogH4 q11EdgeS004G038082F01LogH5_exact hBridge32
theorem q11EdgeS004G038082F01LogH3_exact : hsum (q11EdgeS004G038082F01LogY ^ 2) 3 3 = q11EdgeS004G038082F01LogH3 := by
  have hBridge1 : q11EdgeS004G038082F01LogY = N3.frac (-338653560807) (1860369694745) := rfl
  have hInt2 : (1860369694745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1860369694745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3460975401125604480615025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-338653560807 : Int) * (-338653560807 : Int) * (3460975401125604480615025 : Int) = (114686234247260446491249 : Int) * 1860369694745 * 1860369694745 := rfl
  have hBridge6 : (q11EdgeS004G038082F01LogY * q11EdgeS004G038082F01LogY) = N3.frac (114686234247260446491249) (3460975401125604480615025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G038082F01LogY ^ 2) = (q11EdgeS004G038082F01LogY * q11EdgeS004G038082F01LogY) := pow_two q11EdgeS004G038082F01LogY
  have hBridge8 : (q11EdgeS004G038082F01LogY ^ 2) = N3.frac (114686234247260446491249) (3460975401125604480615025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G038082F01LogH3 = N3.frac (135249852985383459570954303884113476144878140766807) (922333005994133490398468152291397754707173692798125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G038082F01LogH4 = N3.frac (39102905520606993305186516) (342636564711434843580887475) := rfl
  have hInt19 : (3460975401125604480615025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (342636564711434843580887475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (131761857999161927199781164613056822101024813256875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (114686234247260446491249 : Int) * (39102905520606993305186516 : Int) * (131761857999161927199781164613056822101024813256875 : Int) = (498284998031647481596162753008093434836189644276 : Int) * 3460975401125604480615025 * 342636564711434843580887475 := rfl
  have hBridge23 : ((q11EdgeS004G038082F01LogY ^ 2) * q11EdgeS004G038082F01LogH4) = N3.frac (498284998031647481596162753008093434836189644276) (131761857999161927199781164613056822101024813256875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (131761857999161927199781164613056822101024813256875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (922333005994133490398468152291397754707173692798125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 131761857999161927199781164613056822101024813256875 + (498284998031647481596162753008093434836189644276 : Int) * 7) * (922333005994133490398468152291397754707173692798125 : Int) = (135249852985383459570954303884113476144878140766807 : Int) * 7 * 131761857999161927199781164613056822101024813256875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G038082F01LogY ^ 2) * q11EdgeS004G038082F01LogH4)) = N3.frac (135249852985383459570954303884113476144878140766807) (922333005994133490398468152291397754707173692798125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (922333005994133490398468152291397754707173692798125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (922333005994133490398468152291397754707173692798125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (135249852985383459570954303884113476144878140766807 : Int) * 922333005994133490398468152291397754707173692798125 = (135249852985383459570954303884113476144878140766807 : Int) * 922333005994133490398468152291397754707173692798125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G038082F01LogY ^ 2) * q11EdgeS004G038082F01LogH4)) = q11EdgeS004G038082F01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G038082F01LogY ^ 2) 3 2 q11EdgeS004G038082F01LogH4 q11EdgeS004G038082F01LogH3 q11EdgeS004G038082F01LogH4_exact hBridge32
theorem q11EdgeS004G038082F01LogH2_exact : hsum (q11EdgeS004G038082F01LogY ^ 2) 2 4 = q11EdgeS004G038082F01LogH2 := by
  have hBridge1 : q11EdgeS004G038082F01LogY = N3.frac (-338653560807) (1860369694745) := rfl
  have hInt2 : (1860369694745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1860369694745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3460975401125604480615025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-338653560807 : Int) * (-338653560807 : Int) * (3460975401125604480615025 : Int) = (114686234247260446491249 : Int) * 1860369694745 * 1860369694745 := rfl
  have hBridge6 : (q11EdgeS004G038082F01LogY * q11EdgeS004G038082F01LogY) = N3.frac (114686234247260446491249) (3460975401125604480615025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G038082F01LogY ^ 2) = (q11EdgeS004G038082F01LogY * q11EdgeS004G038082F01LogY) := pow_two q11EdgeS004G038082F01LogY
  have hBridge8 : (q11EdgeS004G038082F01LogY ^ 2) = N3.frac (114686234247260446491249) (3460975401125604480615025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G038082F01LogH2 = N3.frac (653945665399775368811396873679529505551602035173390856172283269792108537568) (3192171845391930718751355840286075947945599807824820491965492736013166828125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G038082F01LogH3 = N3.frac (135249852985383459570954303884113476144878140766807) (922333005994133490398468152291397754707173692798125) := rfl
  have hInt19 : (3460975401125604480615025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (922333005994133490398468152291397754707173692798125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3192171845391930718751355840286075947945599807824820491965492736013166828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (114686234247260446491249 : Int) * (135249852985383459570954303884113476144878140766807 : Int) * (3192171845391930718751355840286075947945599807824820491965492736013166828125 : Int) = (15511296321389225061125705622314315962482073608426757779184722589475171943 : Int) * 3460975401125604480615025 * 922333005994133490398468152291397754707173692798125 := rfl
  have hBridge23 : ((q11EdgeS004G038082F01LogY ^ 2) * q11EdgeS004G038082F01LogH3) = N3.frac (15511296321389225061125705622314315962482073608426757779184722589475171943) (3192171845391930718751355840286075947945599807824820491965492736013166828125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3192171845391930718751355840286075947945599807824820491965492736013166828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3192171845391930718751355840286075947945599807824820491965492736013166828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3192171845391930718751355840286075947945599807824820491965492736013166828125 + (15511296321389225061125705622314315962482073608426757779184722589475171943 : Int) * 5) * (3192171845391930718751355840286075947945599807824820491965492736013166828125 : Int) = (653945665399775368811396873679529505551602035173390856172283269792108537568 : Int) * 5 * 3192171845391930718751355840286075947945599807824820491965492736013166828125 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G038082F01LogY ^ 2) * q11EdgeS004G038082F01LogH3)) = N3.frac (653945665399775368811396873679529505551602035173390856172283269792108537568) (3192171845391930718751355840286075947945599807824820491965492736013166828125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3192171845391930718751355840286075947945599807824820491965492736013166828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3192171845391930718751355840286075947945599807824820491965492736013166828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (653945665399775368811396873679529505551602035173390856172283269792108537568 : Int) * 3192171845391930718751355840286075947945599807824820491965492736013166828125 = (653945665399775368811396873679529505551602035173390856172283269792108537568 : Int) * 3192171845391930718751355840286075947945599807824820491965492736013166828125 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G038082F01LogY ^ 2) * q11EdgeS004G038082F01LogH3)) = q11EdgeS004G038082F01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G038082F01LogY ^ 2) 2 3 q11EdgeS004G038082F01LogH3 q11EdgeS004G038082F01LogH2 q11EdgeS004G038082F01LogH3_exact hBridge32
theorem q11EdgeS004G038082F01LogH1_exact : hsum (q11EdgeS004G038082F01LogY ^ 2) 1 5 = q11EdgeS004G038082F01LogH1 := by
  have hBridge1 : q11EdgeS004G038082F01LogY = N3.frac (-338653560807) (1860369694745) := rfl
  have hInt2 : (1860369694745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1860369694745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3460975401125604480615025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-338653560807 : Int) * (-338653560807 : Int) * (3460975401125604480615025 : Int) = (114686234247260446491249 : Int) * 1860369694745 * 1860369694745 := rfl
  have hBridge6 : (q11EdgeS004G038082F01LogY * q11EdgeS004G038082F01LogY) = N3.frac (114686234247260446491249) (3460975401125604480615025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G038082F01LogY ^ 2) = (q11EdgeS004G038082F01LogY * q11EdgeS004G038082F01LogY) := pow_two q11EdgeS004G038082F01LogY
  have hBridge8 : (q11EdgeS004G038082F01LogY ^ 2) = N3.frac (114686234247260446491249) (3460975401125604480615025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G038082F01LogH1 = N3.frac (11273023930368256224277167973652077227289119745901635590794369776979997090143111737272112815366805421) (33144084699201595524507154025894268445714877002278567095905402592939661961114824647074163785402734375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G038082F01LogH2 = N3.frac (653945665399775368811396873679529505551602035173390856172283269792108537568) (3192171845391930718751355840286075947945599807824820491965492736013166828125) := rfl
  have hInt19 : (3460975401125604480615025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3192171845391930718751355840286075947945599807824820491965492736013166828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (11048028233067198508169051341964756148571625667426189031968467530979887320371608215691387928467578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (114686234247260446491249 : Int) * (653945665399775368811396873679529505551602035173390856172283269792108537568 : Int) * (11048028233067198508169051341964756148571625667426189031968467530979887320371608215691387928467578125 : Int) = (74998565767019238702705543895773692905831359491815519608634082000036589923834507193574962299742432 : Int) * 3460975401125604480615025 * 3192171845391930718751355840286075947945599807824820491965492736013166828125 := rfl
  have hBridge23 : ((q11EdgeS004G038082F01LogY ^ 2) * q11EdgeS004G038082F01LogH2) = N3.frac (74998565767019238702705543895773692905831359491815519608634082000036589923834507193574962299742432) (11048028233067198508169051341964756148571625667426189031968467530979887320371608215691387928467578125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (11048028233067198508169051341964756148571625667426189031968467530979887320371608215691387928467578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (33144084699201595524507154025894268445714877002278567095905402592939661961114824647074163785402734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 11048028233067198508169051341964756148571625667426189031968467530979887320371608215691387928467578125 + (74998565767019238702705543895773692905831359491815519608634082000036589923834507193574962299742432 : Int) * 3) * (33144084699201595524507154025894268445714877002278567095905402592939661961114824647074163785402734375 : Int) = (11273023930368256224277167973652077227289119745901635590794369776979997090143111737272112815366805421 : Int) * 3 * 11048028233067198508169051341964756148571625667426189031968467530979887320371608215691387928467578125 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G038082F01LogY ^ 2) * q11EdgeS004G038082F01LogH2)) = N3.frac (11273023930368256224277167973652077227289119745901635590794369776979997090143111737272112815366805421) (33144084699201595524507154025894268445714877002278567095905402592939661961114824647074163785402734375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (33144084699201595524507154025894268445714877002278567095905402592939661961114824647074163785402734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (33144084699201595524507154025894268445714877002278567095905402592939661961114824647074163785402734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11273023930368256224277167973652077227289119745901635590794369776979997090143111737272112815366805421 : Int) * 33144084699201595524507154025894268445714877002278567095905402592939661961114824647074163785402734375 = (11273023930368256224277167973652077227289119745901635590794369776979997090143111737272112815366805421 : Int) * 33144084699201595524507154025894268445714877002278567095905402592939661961114824647074163785402734375 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G038082F01LogY ^ 2) * q11EdgeS004G038082F01LogH2)) = q11EdgeS004G038082F01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G038082F01LogY ^ 2) 1 4 q11EdgeS004G038082F01LogH2 q11EdgeS004G038082F01LogH1 q11EdgeS004G038082F01LogH2_exact hBridge32
theorem q11EdgeS004G038082F01LogH0_exact : hsum (q11EdgeS004G038082F01LogY ^ 2) 0 6 = q11EdgeS004G038082F01LogH0 := by
  have hBridge1 : q11EdgeS004G038082F01LogY = N3.frac (-338653560807) (1860369694745) := rfl
  have hInt2 : (1860369694745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1860369694745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3460975401125604480615025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-338653560807 : Int) * (-338653560807 : Int) * (3460975401125604480615025 : Int) = (114686234247260446491249 : Int) * 1860369694745 * 1860369694745 := rfl
  have hBridge6 : (q11EdgeS004G038082F01LogY * q11EdgeS004G038082F01LogY) = N3.frac (114686234247260446491249) (3460975401125604480615025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G038082F01LogY ^ 2) = (q11EdgeS004G038082F01LogY * q11EdgeS004G038082F01LogY) := pow_two q11EdgeS004G038082F01LogY
  have hBridge8 : (q11EdgeS004G038082F01LogY ^ 2) = N3.frac (114686234247260446491249) (3460975401125604480615025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G038082F01LogH0 = N3.frac (38667907499971146154737787907800260596283025406424615132971241957735815993998831586674860502061497540179204541098374090415068) (38236953945586750664791522081763563247557353897502263157805852220239490091569961593892170283881828480759746332955772236328125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G038082F01LogH1 = N3.frac (11273023930368256224277167973652077227289119745901635590794369776979997090143111737272112815366805421) (33144084699201595524507154025894268445714877002278567095905402592939661961114824647074163785402734375) := rfl
  have hInt19 : (3460975401125604480615025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (33144084699201595524507154025894268445714877002278567095905402592939661961114824647074163785402734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (38236953945586750664791522081763563247557353897502263157805852220239490091569961593892170283881828480759746332955772236328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (114686234247260446491249 : Int) * (11273023930368256224277167973652077227289119745901635590794369776979997090143111737272112815366805421 : Int) * (38236953945586750664791522081763563247557353897502263157805852220239490091569961593892170283881828480759746332955772236328125 : Int) = (430953554384395489946265826036697348725671508922351975165389737496325902428869992782690218179669059419458208142601854086943 : Int) * 3460975401125604480615025 * 33144084699201595524507154025894268445714877002278567095905402592939661961114824647074163785402734375 := rfl
  have hBridge23 : ((q11EdgeS004G038082F01LogY ^ 2) * q11EdgeS004G038082F01LogH1) = N3.frac (430953554384395489946265826036697348725671508922351975165389737496325902428869992782690218179669059419458208142601854086943) (38236953945586750664791522081763563247557353897502263157805852220239490091569961593892170283881828480759746332955772236328125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (38236953945586750664791522081763563247557353897502263157805852220239490091569961593892170283881828480759746332955772236328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (38236953945586750664791522081763563247557353897502263157805852220239490091569961593892170283881828480759746332955772236328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 38236953945586750664791522081763563247557353897502263157805852220239490091569961593892170283881828480759746332955772236328125 + (430953554384395489946265826036697348725671508922351975165389737496325902428869992782690218179669059419458208142601854086943 : Int) * 1) * (38236953945586750664791522081763563247557353897502263157805852220239490091569961593892170283881828480759746332955772236328125 : Int) = (38667907499971146154737787907800260596283025406424615132971241957735815993998831586674860502061497540179204541098374090415068 : Int) * 1 * 38236953945586750664791522081763563247557353897502263157805852220239490091569961593892170283881828480759746332955772236328125 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G038082F01LogY ^ 2) * q11EdgeS004G038082F01LogH1)) = N3.frac (38667907499971146154737787907800260596283025406424615132971241957735815993998831586674860502061497540179204541098374090415068) (38236953945586750664791522081763563247557353897502263157805852220239490091569961593892170283881828480759746332955772236328125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (38236953945586750664791522081763563247557353897502263157805852220239490091569961593892170283881828480759746332955772236328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (38236953945586750664791522081763563247557353897502263157805852220239490091569961593892170283881828480759746332955772236328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (38667907499971146154737787907800260596283025406424615132971241957735815993998831586674860502061497540179204541098374090415068 : Int) * 38236953945586750664791522081763563247557353897502263157805852220239490091569961593892170283881828480759746332955772236328125 = (38667907499971146154737787907800260596283025406424615132971241957735815993998831586674860502061497540179204541098374090415068 : Int) * 38236953945586750664791522081763563247557353897502263157805852220239490091569961593892170283881828480759746332955772236328125 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G038082F01LogY ^ 2) * q11EdgeS004G038082F01LogH1)) = q11EdgeS004G038082F01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G038082F01LogY ^ 2) 0 5 q11EdgeS004G038082F01LogH1 q11EdgeS004G038082F01LogH0 q11EdgeS004G038082F01LogH1_exact hBridge32
theorem q11EdgeS004G038082F01LogP0_exact : (q11EdgeS004G038082F01LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G038082F01LogP0 := by
  have hBridge1 : q11EdgeS004G038082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G038082F01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G038082F01LogP1_exact : (q11EdgeS004G038082F01LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G038082F01LogP1 := by
  have hBridge1 : q11EdgeS004G038082F01LogP1 = N3.frac (114686234247260446491249) (3460975401125604480615025) := rfl
  have hBridge2 : q11EdgeS004G038082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G038082F01LogY = N3.frac (-338653560807) (1860369694745) := rfl
  have hInt4 : (1860369694745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1860369694745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3460975401125604480615025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-338653560807 : Int) * (-338653560807 : Int) * (3460975401125604480615025 : Int) = (114686234247260446491249 : Int) * 1860369694745 * 1860369694745 := rfl
  have hBridge8 : (q11EdgeS004G038082F01LogY * q11EdgeS004G038082F01LogY) = N3.frac (114686234247260446491249) (3460975401125604480615025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G038082F01LogY ^ 2) = (q11EdgeS004G038082F01LogY * q11EdgeS004G038082F01LogY) := pow_two q11EdgeS004G038082F01LogY
  have hBridge10 : (q11EdgeS004G038082F01LogY ^ 2) = N3.frac (114686234247260446491249) (3460975401125604480615025) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3460975401125604480615025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3460975401125604480615025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (114686234247260446491249 : Int) * (3460975401125604480615025 : Int) = (114686234247260446491249 : Int) * 1 * 3460975401125604480615025 := rfl
  have hBridge15 : (q11EdgeS004G038082F01LogP0 * (q11EdgeS004G038082F01LogY ^ 2)) = N3.frac (114686234247260446491249) (3460975401125604480615025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3460975401125604480615025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3460975401125604480615025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (114686234247260446491249 : Int) * 3460975401125604480615025 = (114686234247260446491249 : Int) * 3460975401125604480615025 := rfl
  have hBridge19 : (q11EdgeS004G038082F01LogP0 * (q11EdgeS004G038082F01LogY ^ 2)) = q11EdgeS004G038082F01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G038082F01LogY ^ 2) 0 q11EdgeS004G038082F01LogP0 q11EdgeS004G038082F01LogP1 q11EdgeS004G038082F01LogP0_exact hBridge19
theorem q11EdgeS004G038082F01LogP2_exact : (q11EdgeS004G038082F01LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G038082F01LogP2 := by
  have hBridge1 : q11EdgeS004G038082F01LogP2 = N3.frac (13152932325817494911617451931583809915433580001) (11978350727196538836343742237550620191002255750625) := rfl
  have hBridge2 : q11EdgeS004G038082F01LogP1 = N3.frac (114686234247260446491249) (3460975401125604480615025) := rfl
  have hBridge3 : q11EdgeS004G038082F01LogY = N3.frac (-338653560807) (1860369694745) := rfl
  have hInt4 : (1860369694745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1860369694745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3460975401125604480615025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-338653560807 : Int) * (-338653560807 : Int) * (3460975401125604480615025 : Int) = (114686234247260446491249 : Int) * 1860369694745 * 1860369694745 := rfl
  have hBridge8 : (q11EdgeS004G038082F01LogY * q11EdgeS004G038082F01LogY) = N3.frac (114686234247260446491249) (3460975401125604480615025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G038082F01LogY ^ 2) = (q11EdgeS004G038082F01LogY * q11EdgeS004G038082F01LogY) := pow_two q11EdgeS004G038082F01LogY
  have hBridge10 : (q11EdgeS004G038082F01LogY ^ 2) = N3.frac (114686234247260446491249) (3460975401125604480615025) := hBridge9.trans hBridge8
  have hInt11 : (3460975401125604480615025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3460975401125604480615025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11978350727196538836343742237550620191002255750625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (114686234247260446491249 : Int) * (114686234247260446491249 : Int) * (11978350727196538836343742237550620191002255750625 : Int) = (13152932325817494911617451931583809915433580001 : Int) * 3460975401125604480615025 * 3460975401125604480615025 := rfl
  have hBridge15 : (q11EdgeS004G038082F01LogP1 * (q11EdgeS004G038082F01LogY ^ 2)) = N3.frac (13152932325817494911617451931583809915433580001) (11978350727196538836343742237550620191002255750625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11978350727196538836343742237550620191002255750625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11978350727196538836343742237550620191002255750625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (13152932325817494911617451931583809915433580001 : Int) * 11978350727196538836343742237550620191002255750625 = (13152932325817494911617451931583809915433580001 : Int) * 11978350727196538836343742237550620191002255750625 := rfl
  have hBridge19 : (q11EdgeS004G038082F01LogP1 * (q11EdgeS004G038082F01LogY ^ 2)) = q11EdgeS004G038082F01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G038082F01LogY ^ 2) 1 q11EdgeS004G038082F01LogP1 q11EdgeS004G038082F01LogP2 q11EdgeS004G038082F01LogP1_exact hBridge19
theorem q11EdgeS004G038082F01LogP3_exact : (q11EdgeS004G038082F01LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G038082F01LogP3 := by
  have hBridge1 : q11EdgeS004G038082F01LogP3 = N3.frac (1508460277757069382278384369284153118397071737460350545570771187911249) (41456777212882217126640984938780207116176620880841824570980425143028140625) := rfl
  have hBridge2 : q11EdgeS004G038082F01LogP2 = N3.frac (13152932325817494911617451931583809915433580001) (11978350727196538836343742237550620191002255750625) := rfl
  have hBridge3 : q11EdgeS004G038082F01LogY = N3.frac (-338653560807) (1860369694745) := rfl
  have hInt4 : (1860369694745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1860369694745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3460975401125604480615025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-338653560807 : Int) * (-338653560807 : Int) * (3460975401125604480615025 : Int) = (114686234247260446491249 : Int) * 1860369694745 * 1860369694745 := rfl
  have hBridge8 : (q11EdgeS004G038082F01LogY * q11EdgeS004G038082F01LogY) = N3.frac (114686234247260446491249) (3460975401125604480615025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G038082F01LogY ^ 2) = (q11EdgeS004G038082F01LogY * q11EdgeS004G038082F01LogY) := pow_two q11EdgeS004G038082F01LogY
  have hBridge10 : (q11EdgeS004G038082F01LogY ^ 2) = N3.frac (114686234247260446491249) (3460975401125604480615025) := hBridge9.trans hBridge8
  have hInt11 : (11978350727196538836343742237550620191002255750625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3460975401125604480615025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (41456777212882217126640984938780207116176620880841824570980425143028140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (13152932325817494911617451931583809915433580001 : Int) * (114686234247260446491249 : Int) * (41456777212882217126640984938780207116176620880841824570980425143028140625 : Int) = (1508460277757069382278384369284153118397071737460350545570771187911249 : Int) * 11978350727196538836343742237550620191002255750625 * 3460975401125604480615025 := rfl
  have hBridge15 : (q11EdgeS004G038082F01LogP2 * (q11EdgeS004G038082F01LogY ^ 2)) = N3.frac (1508460277757069382278384369284153118397071737460350545570771187911249) (41456777212882217126640984938780207116176620880841824570980425143028140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (41456777212882217126640984938780207116176620880841824570980425143028140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (41456777212882217126640984938780207116176620880841824570980425143028140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1508460277757069382278384369284153118397071737460350545570771187911249 : Int) * 41456777212882217126640984938780207116176620880841824570980425143028140625 = (1508460277757069382278384369284153118397071737460350545570771187911249 : Int) * 41456777212882217126640984938780207116176620880841824570980425143028140625 := rfl
  have hBridge19 : (q11EdgeS004G038082F01LogP2 * (q11EdgeS004G038082F01LogY ^ 2)) = q11EdgeS004G038082F01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G038082F01LogY ^ 2) 2 q11EdgeS004G038082F01LogP2 q11EdgeS004G038082F01LogP3 q11EdgeS004G038082F01LogP2_exact hBridge19
theorem q11EdgeS004G038082F01LogP4_exact : (q11EdgeS004G038082F01LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G038082F01LogP4 := by
  have hBridge1 : q11EdgeS004G038082F01LogP4 = N3.frac (172999628767534816122740701020645189311818718010786026549241405187079427694247011447267160001) (143480886143729850755442225220321508423008125550989467947642435467271263900929976827160882187890625) := rfl
  have hBridge2 : q11EdgeS004G038082F01LogP3 = N3.frac (1508460277757069382278384369284153118397071737460350545570771187911249) (41456777212882217126640984938780207116176620880841824570980425143028140625) := rfl
  have hBridge3 : q11EdgeS004G038082F01LogY = N3.frac (-338653560807) (1860369694745) := rfl
  have hInt4 : (1860369694745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1860369694745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3460975401125604480615025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-338653560807 : Int) * (-338653560807 : Int) * (3460975401125604480615025 : Int) = (114686234247260446491249 : Int) * 1860369694745 * 1860369694745 := rfl
  have hBridge8 : (q11EdgeS004G038082F01LogY * q11EdgeS004G038082F01LogY) = N3.frac (114686234247260446491249) (3460975401125604480615025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G038082F01LogY ^ 2) = (q11EdgeS004G038082F01LogY * q11EdgeS004G038082F01LogY) := pow_two q11EdgeS004G038082F01LogY
  have hBridge10 : (q11EdgeS004G038082F01LogY ^ 2) = N3.frac (114686234247260446491249) (3460975401125604480615025) := hBridge9.trans hBridge8
  have hInt11 : (41456777212882217126640984938780207116176620880841824570980425143028140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3460975401125604480615025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (143480886143729850755442225220321508423008125550989467947642435467271263900929976827160882187890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1508460277757069382278384369284153118397071737460350545570771187911249 : Int) * (114686234247260446491249 : Int) * (143480886143729850755442225220321508423008125550989467947642435467271263900929976827160882187890625 : Int) = (172999628767534816122740701020645189311818718010786026549241405187079427694247011447267160001 : Int) * 41456777212882217126640984938780207116176620880841824570980425143028140625 * 3460975401125604480615025 := rfl
  have hBridge15 : (q11EdgeS004G038082F01LogP3 * (q11EdgeS004G038082F01LogY ^ 2)) = N3.frac (172999628767534816122740701020645189311818718010786026549241405187079427694247011447267160001) (143480886143729850755442225220321508423008125550989467947642435467271263900929976827160882187890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (143480886143729850755442225220321508423008125550989467947642435467271263900929976827160882187890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (143480886143729850755442225220321508423008125550989467947642435467271263900929976827160882187890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (172999628767534816122740701020645189311818718010786026549241405187079427694247011447267160001 : Int) * 143480886143729850755442225220321508423008125550989467947642435467271263900929976827160882187890625 = (172999628767534816122740701020645189311818718010786026549241405187079427694247011447267160001 : Int) * 143480886143729850755442225220321508423008125550989467947642435467271263900929976827160882187890625 := rfl
  have hBridge19 : (q11EdgeS004G038082F01LogP3 * (q11EdgeS004G038082F01LogY ^ 2)) = q11EdgeS004G038082F01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G038082F01LogY ^ 2) 3 q11EdgeS004G038082F01LogP3 q11EdgeS004G038082F01LogP4 q11EdgeS004G038082F01LogP3_exact hBridge19
theorem q11EdgeS004G038082F01LogP5_exact : (q11EdgeS004G038082F01LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G038082F01LogP5 := by
  have hBridge1 : q11EdgeS004G038082F01LogP5 = N3.frac (19840675949522594976880596346037320374587171812050678655493331456988100585640756994493809632379659823459165529331249) (496583817475152606036253533529396925292952648019509911140335743119993377812596903816781432258205564685191510817607431640625) := rfl
  have hBridge2 : q11EdgeS004G038082F01LogP4 = N3.frac (172999628767534816122740701020645189311818718010786026549241405187079427694247011447267160001) (143480886143729850755442225220321508423008125550989467947642435467271263900929976827160882187890625) := rfl
  have hBridge3 : q11EdgeS004G038082F01LogY = N3.frac (-338653560807) (1860369694745) := rfl
  have hInt4 : (1860369694745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1860369694745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3460975401125604480615025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-338653560807 : Int) * (-338653560807 : Int) * (3460975401125604480615025 : Int) = (114686234247260446491249 : Int) * 1860369694745 * 1860369694745 := rfl
  have hBridge8 : (q11EdgeS004G038082F01LogY * q11EdgeS004G038082F01LogY) = N3.frac (114686234247260446491249) (3460975401125604480615025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G038082F01LogY ^ 2) = (q11EdgeS004G038082F01LogY * q11EdgeS004G038082F01LogY) := pow_two q11EdgeS004G038082F01LogY
  have hBridge10 : (q11EdgeS004G038082F01LogY ^ 2) = N3.frac (114686234247260446491249) (3460975401125604480615025) := hBridge9.trans hBridge8
  have hInt11 : (143480886143729850755442225220321508423008125550989467947642435467271263900929976827160882187890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3460975401125604480615025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (496583817475152606036253533529396925292952648019509911140335743119993377812596903816781432258205564685191510817607431640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (172999628767534816122740701020645189311818718010786026549241405187079427694247011447267160001 : Int) * (114686234247260446491249 : Int) * (496583817475152606036253533529396925292952648019509911140335743119993377812596903816781432258205564685191510817607431640625 : Int) = (19840675949522594976880596346037320374587171812050678655493331456988100585640756994493809632379659823459165529331249 : Int) * 143480886143729850755442225220321508423008125550989467947642435467271263900929976827160882187890625 * 3460975401125604480615025 := rfl
  have hBridge15 : (q11EdgeS004G038082F01LogP4 * (q11EdgeS004G038082F01LogY ^ 2)) = N3.frac (19840675949522594976880596346037320374587171812050678655493331456988100585640756994493809632379659823459165529331249) (496583817475152606036253533529396925292952648019509911140335743119993377812596903816781432258205564685191510817607431640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (496583817475152606036253533529396925292952648019509911140335743119993377812596903816781432258205564685191510817607431640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (496583817475152606036253533529396925292952648019509911140335743119993377812596903816781432258205564685191510817607431640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (19840675949522594976880596346037320374587171812050678655493331456988100585640756994493809632379659823459165529331249 : Int) * 496583817475152606036253533529396925292952648019509911140335743119993377812596903816781432258205564685191510817607431640625 = (19840675949522594976880596346037320374587171812050678655493331456988100585640756994493809632379659823459165529331249 : Int) * 496583817475152606036253533529396925292952648019509911140335743119993377812596903816781432258205564685191510817607431640625 := rfl
  have hBridge19 : (q11EdgeS004G038082F01LogP4 * (q11EdgeS004G038082F01LogY ^ 2)) = q11EdgeS004G038082F01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G038082F01LogY ^ 2) 4 q11EdgeS004G038082F01LogP4 q11EdgeS004G038082F01LogP5 q11EdgeS004G038082F01LogP4_exact hBridge19
theorem q11EdgeS004G038082F01LogP6_exact : (q11EdgeS004G038082F01LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G038082F01LogP6 := by
  have hBridge1 : q11EdgeS004G038082F01LogP6 = N3.frac (2275452409570934909772895203189062298277646282694846916964566141373743563893484049019995957882142790083016764715287526511028316595500740001) (1718664376878550250688310512089055686558513128427272679529809640411179233031382408274612246781906597619125263973757439420162062501580260644775390625) := rfl
  have hBridge2 : q11EdgeS004G038082F01LogP5 = N3.frac (19840675949522594976880596346037320374587171812050678655493331456988100585640756994493809632379659823459165529331249) (496583817475152606036253533529396925292952648019509911140335743119993377812596903816781432258205564685191510817607431640625) := rfl
  have hBridge3 : q11EdgeS004G038082F01LogY = N3.frac (-338653560807) (1860369694745) := rfl
  have hInt4 : (1860369694745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1860369694745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3460975401125604480615025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-338653560807 : Int) * (-338653560807 : Int) * (3460975401125604480615025 : Int) = (114686234247260446491249 : Int) * 1860369694745 * 1860369694745 := rfl
  have hBridge8 : (q11EdgeS004G038082F01LogY * q11EdgeS004G038082F01LogY) = N3.frac (114686234247260446491249) (3460975401125604480615025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G038082F01LogY ^ 2) = (q11EdgeS004G038082F01LogY * q11EdgeS004G038082F01LogY) := pow_two q11EdgeS004G038082F01LogY
  have hBridge10 : (q11EdgeS004G038082F01LogY ^ 2) = N3.frac (114686234247260446491249) (3460975401125604480615025) := hBridge9.trans hBridge8
  have hInt11 : (496583817475152606036253533529396925292952648019509911140335743119993377812596903816781432258205564685191510817607431640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3460975401125604480615025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1718664376878550250688310512089055686558513128427272679529809640411179233031382408274612246781906597619125263973757439420162062501580260644775390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (19840675949522594976880596346037320374587171812050678655493331456988100585640756994493809632379659823459165529331249 : Int) * (114686234247260446491249 : Int) * (1718664376878550250688310512089055686558513128427272679529809640411179233031382408274612246781906597619125263973757439420162062501580260644775390625 : Int) = (2275452409570934909772895203189062298277646282694846916964566141373743563893484049019995957882142790083016764715287526511028316595500740001 : Int) * 496583817475152606036253533529396925292952648019509911140335743119993377812596903816781432258205564685191510817607431640625 * 3460975401125604480615025 := rfl
  have hBridge15 : (q11EdgeS004G038082F01LogP5 * (q11EdgeS004G038082F01LogY ^ 2)) = N3.frac (2275452409570934909772895203189062298277646282694846916964566141373743563893484049019995957882142790083016764715287526511028316595500740001) (1718664376878550250688310512089055686558513128427272679529809640411179233031382408274612246781906597619125263973757439420162062501580260644775390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1718664376878550250688310512089055686558513128427272679529809640411179233031382408274612246781906597619125263973757439420162062501580260644775390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1718664376878550250688310512089055686558513128427272679529809640411179233031382408274612246781906597619125263973757439420162062501580260644775390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2275452409570934909772895203189062298277646282694846916964566141373743563893484049019995957882142790083016764715287526511028316595500740001 : Int) * 1718664376878550250688310512089055686558513128427272679529809640411179233031382408274612246781906597619125263973757439420162062501580260644775390625 = (2275452409570934909772895203189062298277646282694846916964566141373743563893484049019995957882142790083016764715287526511028316595500740001 : Int) * 1718664376878550250688310512089055686558513128427272679529809640411179233031382408274612246781906597619125263973757439420162062501580260644775390625 := rfl
  have hBridge19 : (q11EdgeS004G038082F01LogP5 * (q11EdgeS004G038082F01LogY ^ 2)) = q11EdgeS004G038082F01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G038082F01LogY ^ 2) 5 q11EdgeS004G038082F01LogP5 q11EdgeS004G038082F01LogP6 q11EdgeS004G038082F01LogP5_exact hBridge19
def q11EdgeS004G038082F01LogPositive : QI := ⟨((2643681335939 : Rat) / 1099511627776), ((2643681337037 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G038082F01LogPositive_exact : logPos q11EdgeS004G038082F01LogArgument q11EdgeS004G038082F01LogK = q11EdgeS004G038082F01LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G038082F01LogArgument q11EdgeS004G038082F01LogK q11EdgeS004G038082F01LogDown q11EdgeS004G038082F01LogUp q11EdgeS004G038082F01LogY q11EdgeS004G038082F01LogH0 q11EdgeS004G038082F01LogP6 q11EdgeS004G038082F01LogPositive
    q11EdgeS004G038082F01LogDown_exact q11EdgeS004G038082F01LogUp_exact q11EdgeS004G038082F01LogY_exact q11EdgeS004G038082F01LogH0_exact q11EdgeS004G038082F01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G038082F01LogDown = N3.frac (760858066969) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G038082F01LogUp = N3.frac (380429033485) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G038082F01LogY = N3.frac (-338653560807) (1860369694745) := rfl
  have hBridge7 : q11EdgeS004G038082F01LogH0 = N3.frac (38667907499971146154737787907800260596283025406424615132971241957735815993998831586674860502061497540179204541098374090415068) (38236953945586750664791522081763563247557353897502263157805852220239490091569961593892170283881828480759746332955772236328125) := rfl
  have hBridge8 : q11EdgeS004G038082F01LogP6 = N3.frac (2275452409570934909772895203189062298277646282694846916964566141373743563893484049019995957882142790083016764715287526511028316595500740001) (1718664376878550250688310512089055686558513128427272679529809640411179233031382408274612246781906597619125263973757439420162062501580260644775390625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (760858066969 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 760858066968 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G038082F01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1860369694745 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1860369694744 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-338653560807 : Int) * 1 < (0 : Int) * 1860369694745 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 338653560806 rfl
  have hBridge16 : q11EdgeS004G038082F01LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G038082F01LogY) = N3.frac (338653560807) (1860369694745) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-338653560807) (1860369694745))
  have hInt18 : (1860369694745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (38236953945586750664791522081763563247557353897502263157805852220239490091569961593892170283881828480759746332955772236328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (71134870339729846674174629754314407090121775337176221328833933058941520692448461548240550487470797244403456391124563128883499905908203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-338653560807 : Int) * (38667907499971146154737787907800260596283025406424615132971241957735815993998831586674860502061497540179204541098374090415068 : Int) * (71134870339729846674174629754314407090121775337176221328833933058941520692448461548240550487470797244403456391124563128883499905908203125 : Int) = (-13095024563820929895058977688374904861453779622656544289395248878916395885765446459824947161973125906076559170735748760597212546807039876 : Int) * 1860369694745 * 38236953945586750664791522081763563247557353897502263157805852220239490091569961593892170283881828480759746332955772236328125 := rfl
  have hBridge22 : (q11EdgeS004G038082F01LogY * q11EdgeS004G038082F01LogH0) = N3.frac (-13095024563820929895058977688374904861453779622656544289395248878916395885765446459824947161973125906076559170735748760597212546807039876) (71134870339729846674174629754314407090121775337176221328833933058941520692448461548240550487470797244403456391124563128883499905908203125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (71134870339729846674174629754314407090121775337176221328833933058941520692448461548240550487470797244403456391124563128883499905908203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (71134870339729846674174629754314407090121775337176221328833933058941520692448461548240550487470797244403456391124563128883499905908203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-13095024563820929895058977688374904861453779622656544289395248878916395885765446459824947161973125906076559170735748760597212546807039876 : Int) * (71134870339729846674174629754314407090121775337176221328833933058941520692448461548240550487470797244403456391124563128883499905908203125 : Int) = (-26190049127641859790117955376749809722907559245313088578790497757832791771530892919649894323946251812153118341471497521194425093614079752 : Int) * 1 * 71134870339729846674174629754314407090121775337176221328833933058941520692448461548240550487470797244403456391124563128883499905908203125 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G038082F01LogY * q11EdgeS004G038082F01LogH0)) = N3.frac (-26190049127641859790117955376749809722907559245313088578790497757832791771530892919649894323946251812153118341471497521194425093614079752) (71134870339729846674174629754314407090121775337176221328833933058941520692448461548240550487470797244403456391124563128883499905908203125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1860369694745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1718664376878550250688310512089055686558513128427272679529809640411179233031382408274612246781906597619125263973757439420162062501580260644775390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3197351122182654165811155453514891159858167468313320256749750170859703726040076111887203347678894185601793611112776673264759726014494480575838330336119384765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (338653560807 : Int) * (2275452409570934909772895203189062298277646282694846916964566141373743563893484049019995957882142790083016764715287526511028316595500740001 : Int) * (3197351122182654165811155453514891159858167468313320256749750170859703726040076111887203347678894185601793611112776673264759726014494480575838330336119384765625 : Int) = (770590060948065274246614224253625729347080056765436852219816179622086424528226890065877769881534454300835554507509036401791152570273257076542150740807 : Int) * 1860369694745 * 1718664376878550250688310512089055686558513128427272679529809640411179233031382408274612246781906597619125263973757439420162062501580260644775390625 := rfl
  have hBridge32 : ((-q11EdgeS004G038082F01LogY) * q11EdgeS004G038082F01LogP6) = N3.frac (770590060948065274246614224253625729347080056765436852219816179622086424528226890065877769881534454300835554507509036401791152570273257076542150740807) (3197351122182654165811155453514891159858167468313320256749750170859703726040076111887203347678894185601793611112776673264759726014494480575838330336119384765625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1860369694745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1860369694745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3460975401125604480615025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-338653560807 : Int) * (-338653560807 : Int) * (3460975401125604480615025 : Int) = (114686234247260446491249 : Int) * 1860369694745 * 1860369694745 := rfl
  have hBridge37 : (q11EdgeS004G038082F01LogY * q11EdgeS004G038082F01LogY) = N3.frac (114686234247260446491249) (3460975401125604480615025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G038082F01LogY ^ 2) = (q11EdgeS004G038082F01LogY * q11EdgeS004G038082F01LogY) := pow_two q11EdgeS004G038082F01LogY
  have hBridge39 : (q11EdgeS004G038082F01LogY ^ 2) = N3.frac (114686234247260446491249) (3460975401125604480615025) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3460975401125604480615025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3460975401125604480615025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3460975401125604480615025 - (114686234247260446491249 : Int) * 1) * (3460975401125604480615025 : Int) = (3346289166878344034123776 : Int) * 1 * 3460975401125604480615025 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G038082F01LogY ^ 2)) = N3.frac (3346289166878344034123776) (3460975401125604480615025) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (3197351122182654165811155453514891159858167468313320256749750170859703726040076111887203347678894185601793611112776673264759726014494480575838330336119384765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3460975401125604480615025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (3091400597469267717840282457767402228885606060153306080758170115367330017804928686307118716580565442265853625202028381357306885775086605934409862348800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3346289166878344034123776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (770590060948065274246614224253625729347080056765436852219816179622086424528226890065877769881534454300835554507509036401791152570273257076542150740807 : Int) * 3460975401125604480615025 * (3091400597469267717840282457767402228885606060153306080758170115367330017804928686307118716580565442265853625202028381357306885775086605934409862348800000000000 : Int) = (770590060948065274246614224253625729347080056765436852219816179622086424528226890065877769881534454300835554507509036401791152570273257076542150740807 : Int) * 3197351122182654165811155453514891159858167468313320256749750170859703726040076111887203347678894185601793611112776673264759726014494480575838330336119384765625 * (3346289166878344034123776 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G038082F01LogY) * q11EdgeS004G038082F01LogP6) / ((1 : Rat) - (q11EdgeS004G038082F01LogY ^ 2))) = N3.frac (770590060948065274246614224253625729347080056765436852219816179622086424528226890065877769881534454300835554507509036401791152570273257076542150740807) (3091400597469267717840282457767402228885606060153306080758170115367330017804928686307118716580565442265853625202028381357306885775086605934409862348800000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (3091400597469267717840282457767402228885606060153306080758170115367330017804928686307118716580565442265853625202028381357306885775086605934409862348800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1545700298734633858920141228883701114442803030076653040379085057683665008902464343153559358290282721132926812601014190678653442887543302967204931174400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (770590060948065274246614224253625729347080056765436852219816179622086424528226890065877769881534454300835554507509036401791152570273257076542150740807 : Int) * (1545700298734633858920141228883701114442803030076653040379085057683665008902464343153559358290282721132926812601014190678653442887543302967204931174400000000000 : Int) = (770590060948065274246614224253625729347080056765436852219816179622086424528226890065877769881534454300835554507509036401791152570273257076542150740807 : Int) * 1 * 3091400597469267717840282457767402228885606060153306080758170115367330017804928686307118716580565442265853625202028381357306885775086605934409862348800000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G038082F01LogY) * q11EdgeS004G038082F01LogP6) / ((1 : Rat) - (q11EdgeS004G038082F01LogY ^ 2)))) = N3.frac (770590060948065274246614224253625729347080056765436852219816179622086424528226890065877769881534454300835554507509036401791152570273257076542150740807) (1545700298734633858920141228883701114442803030076653040379085057683665008902464343153559358290282721132926812601014190678653442887543302967204931174400000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge61 : (q11EdgeS004G038082F01LogK : Rat) = (4 : Rat) := by simp only [q11EdgeS004G038082F01LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS004G038082F01LogK : Rat) = N3.frac (4) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (4 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G038082F01LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((380429033485 : Int) * 1099511627776 - (760858066969 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS004G038082F01LogUp - q11EdgeS004G038082F01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (760858066969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (760858066969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (760858066969 : Int) = (1 : Int) * 1099511627776 * (760858066969 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G038082F01LogUp - q11EdgeS004G038082F01LogDown) / q11EdgeS004G038082F01LogDown) = N3.frac (1) (760858066969) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (71134870339729846674174629754314407090121775337176221328833933058941520692448461548240550487470797244403456391124563128883499905908203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1545700298734633858920141228883701114442803030076653040379085057683665008902464343153559358290282721132926812601014190678653442887543302967204931174400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (44162865678132395969146892253820031841222943716475801153688144505247571682927552661530267379722363460940766074314691162247241225358380084777283747840000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-26190049127641859790117955376749809722907559245313088578790497757832791771530892919649894323946251812153118341471497521194425093614079752 : Int) * 1545700298734633858920141228883701114442803030076653040379085057683665008902464343153559358290282721132926812601014190678653442887543302967204931174400000000000 - (770590060948065274246614224253625729347080056765436852219816179622086424528226890065877769881534454300835554507509036401791152570273257076542150740807 : Int) * 71134870339729846674174629754314407090121775337176221328833933058941520692448461548240550487470797244403456391124563128883499905908203125) * (44162865678132395969146892253820031841222943716475801153688144505247571682927552661530267379722363460940766074314691162247241225358380084777283747840000000000 : Int) = (-16259643375604907112140562472988037885382828862153670793314871083687736530578899009506392103226669242534952121932799165334634634667171849205719486223389075597 : Int) * 71134870339729846674174629754314407090121775337176221328833933058941520692448461548240550487470797244403456391124563128883499905908203125 * 1545700298734633858920141228883701114442803030076653040379085057683665008902464343153559358290282721132926812601014190678653442887543302967204931174400000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G038082F01LogY * q11EdgeS004G038082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS004G038082F01LogY) * q11EdgeS004G038082F01LogP6) / ((1 : Rat) - (q11EdgeS004G038082F01LogY ^ 2))))) = N3.frac (-16259643375604907112140562472988037885382828862153670793314871083687736530578899009506392103226669242534952121932799165334634634667171849205719486223389075597) (44162865678132395969146892253820031841222943716475801153688144505247571682927552661530267379722363460940766074314691162247241225358380084777283747840000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (4 : Int) * (693147180559945309417 : Int) * (250000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G038082F01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (44162865678132395969146892253820031841222943716475801153688144505247571682927552661530267379722363460940766074314691162247241225358380084777283747840000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (2156389925690058396931000598331056242247214048656044978207428930920291586080446907301282586900506028366248343472397029406603575456952152577015808000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-16259643375604907112140562472988037885382828862153670793314871083687736530578899009506392103226669242534952121932799165334634634667171849205719486223389075597 : Int) * 250000000000000000000 + (693147180559945309417 : Int) * 44162865678132395969146892253820031841222943716475801153688144505247571682927552661530267379722363460940766074314691162247241225358380084777283747840000000000) * (2156389925690058396931000598331056242247214048656044978207428930920291586080446907301282586900506028366248343472397029406603575456952152577015808000000000000000000000 : Int) = (5184854489520277469044072020485880858495586367656616571209489177757380669324184067470577575107227645683940382941154506589862347371765531214461259688239582425356290119 : Int) * 44162865678132395969146892253820031841222943716475801153688144505247571682927552661530267379722363460940766074314691162247241225358380084777283747840000000000 * 250000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G038082F01LogY * q11EdgeS004G038082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS004G038082F01LogY) * q11EdgeS004G038082F01LogP6) / ((1 : Rat) - (q11EdgeS004G038082F01LogY ^ 2))))) + ((q11EdgeS004G038082F01LogK : Rat) * L2.lo)) = N3.frac (5184854489520277469044072020485880858495586367656616571209489177757380669324184067470577575107227645683940382941154506589862347371765531214461259688239582425356290119) (2156389925690058396931000598331056242247214048656044978207428930920291586080446907301282586900506028366248343472397029406603575456952152577015808000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (71134870339729846674174629754314407090121775337176221328833933058941520692448461548240550487470797244403456391124563128883499905908203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1545700298734633858920141228883701114442803030076653040379085057683665008902464343153559358290282721132926812601014190678653442887543302967204931174400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (1545700298734633858920141228883701114442803030076653040379085057683665008902464343153559358290282721132926812601014190678653442887543302967204931174400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-26190049127641859790117955376749809722907559245313088578790497757832791771530892919649894323946251812153118341471497521194425093614079752 : Int) * 1545700298734633858920141228883701114442803030076653040379085057683665008902464343153559358290282721132926812601014190678653442887543302967204931174400000000000 + (770590060948065274246614224253625729347080056765436852219816179622086424528226890065877769881534454300835554507509036401791152570273257076542150740807 : Int) * 71134870339729846674174629754314407090121775337176221328833933058941520692448461548240550487470797244403456391124563128883499905908203125) * (1545700298734633858920141228883701114442803030076653040379085057683665008902464343153559358290282721132926812601014190678653442887543302967204931174400000000000 : Int) = (-569087516604991627028789138061352877481147551481218364235146783489438419326088616276269943481177883725654415665976861771694139409768709581653667864734316164281 : Int) * 71134870339729846674174629754314407090121775337176221328833933058941520692448461548240550487470797244403456391124563128883499905908203125 * 1545700298734633858920141228883701114442803030076653040379085057683665008902464343153559358290282721132926812601014190678653442887543302967204931174400000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G038082F01LogY * q11EdgeS004G038082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G038082F01LogY) * q11EdgeS004G038082F01LogP6) / ((1 : Rat) - (q11EdgeS004G038082F01LogY ^ 2))))) = N3.frac (-569087516604991627028789138061352877481147551481218364235146783489438419326088616276269943481177883725654415665976861771694139409768709581653667864734316164281) (1545700298734633858920141228883701114442803030076653040379085057683665008902464343153559358290282721132926812601014190678653442887543302967204931174400000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (1545700298734633858920141228883701114442803030076653040379085057683665008902464343153559358290282721132926812601014190678653442887543302967204931174400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (760858066969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (1545700298734633858920141228883701114442803030076653040379085057683665008902464343153559358290282721132926812601014190678653442887543302967204931174400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-569087516604991627028789138061352877481147551481218364235146783489438419326088616276269943481177883725654415665976861771694139409768709581653667864734316164281 : Int) * 760858066969 + (1 : Int) * 1545700298734633858920141228883701114442803030076653040379085057683665008902464343153559358290282721132926812601014190678653442887543302967204931174400000000000) * (1545700298734633858920141228883701114442803030076653040379085057683665008902464343153559358290282721132926812601014190678653442887543302967204931174400000000000 : Int) = (-569087516602960104507260019468085016518486555203333997774600248467084470040332226396577818945388457418763783806977939703052944632495577928068912767134316164281 : Int) * 1545700298734633858920141228883701114442803030076653040379085057683665008902464343153559358290282721132926812601014190678653442887543302967204931174400000000000 * 760858066969 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G038082F01LogY * q11EdgeS004G038082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G038082F01LogY) * q11EdgeS004G038082F01LogP6) / ((1 : Rat) - (q11EdgeS004G038082F01LogY ^ 2))))) + ((q11EdgeS004G038082F01LogUp - q11EdgeS004G038082F01LogDown) / q11EdgeS004G038082F01LogDown)) = N3.frac (-569087516602960104507260019468085016518486555203333997774600248467084470040332226396577818945388457418763783806977939703052944632495577928068912767134316164281) (1545700298734633858920141228883701114442803030076653040379085057683665008902464343153559358290282721132926812601014190678653442887543302967204931174400000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (4 : Int) * (693147180559945309418 : Int) * (125000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G038082F01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (125000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (1545700298734633858920141228883701114442803030076653040379085057683665008902464343153559358290282721132926812601014190678653442887543302967204931174400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (15094729479830408778517004188317393695730498340592314847452002516442041102563128351108978108303542198563738404306779205846225028198665068039110656000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-569087516602960104507260019468085016518486555203333997774600248467084470040332226396577818945388457418763783806977939703052944632495577928068912767134316164281 : Int) * 125000000000000000000 + (346573590279972654709 : Int) * 1545700298734633858920141228883701114442803030076653040379085057683665008902464343153559358290282721132926812601014190678653442887543302967204931174400000000000) * (15094729479830408778517004188317393695730498340592314847452002516442041102563128351108978108303542198563738404306779205846225028198665068039110656000000000000000000000 : Int) = (36293981441712368498385090747712053166750286408435957448165559513659993988896686706345611040429839842468967230332526487224651420188877210267301894206685618906037192207 : Int) * 1545700298734633858920141228883701114442803030076653040379085057683665008902464343153559358290282721132926812601014190678653442887543302967204931174400000000000 * 125000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G038082F01LogY * q11EdgeS004G038082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G038082F01LogY) * q11EdgeS004G038082F01LogP6) / ((1 : Rat) - (q11EdgeS004G038082F01LogY ^ 2))))) + ((q11EdgeS004G038082F01LogUp - q11EdgeS004G038082F01LogDown) / q11EdgeS004G038082F01LogDown)) + ((q11EdgeS004G038082F01LogK : Rat) * L2.hi)) = N3.frac (36293981441712368498385090747712053166750286408435957448165559513659993988896686706345611040429839842468967230332526487224651420188877210267301894206685618906037192207) (15094729479830408778517004188317393695730498340592314847452002516442041102563128351108978108303542198563738404306779205846225028198665068039110656000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (2156389925690058396931000598331056242247214048656044978207428930920291586080446907301282586900506028366248343472397029406603575456952152577015808000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (2643681335939 : Int) * 2156389925690058396931000598331056242247214048656044978207428930920291586080446907301282586900506028366248343472397029406603575456952152577015808000000000000000000000 ≤ (5184854489520277469044072020485880858495586367656616571209489177757380669324184067470577575107227645683940382941154506589862347371765531214461259688239582425356290119 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 447294098352678527952980852622437961819749331753405383718427914132917247203718087743128102131021020817265089072859585893015538614724911346229844378016565502194745344 rfl
  have hInt115 : (5184854489520277469044072020485880858495586367656616571209489177757380669324184067470577575107227645683940382941154506589862347371765531214461259688239582425356290119 : Int) * 1099511627776 < ((2643681335939 : Int)+1) * 2156389925690058396931000598331056242247214048656044978207428930920291586080446907301282586900506028366248343472397029406603575456952152577015808000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1709095827337379868978019745708618280427464716902639594489001016787374338876728819558154484769485007548983254399537443513588036842227241230785963621983434497805254655 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G038082F01LogY * q11EdgeS004G038082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS004G038082F01LogY) * q11EdgeS004G038082F01LogP6) / ((1 : Rat) - (q11EdgeS004G038082F01LogY ^ 2))))) + ((q11EdgeS004G038082F01LogK : Rat) * L2.lo))) = N3.frac (2643681335939) 1099511627776 := root129_rdn_cert (2643681335939 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (15094729479830408778517004188317393695730498340592314847452002516442041102563128351108978108303542198563738404306779205846225028198665068039110656000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((2643681337037 : Int)-1) * 15094729479830408778517004188317393695730498340592314847452002516442041102563128351108978108303542198563738404306779205846225028198665068039110656000000000000000000000 < (36293981441712368498385090747712053166750286408435957448165559513659993988896686706345611040429839842468967230332526487224651420188877210267301894206685618906037192207 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14321678331470729474217228445061751273958123983401095502971102517212504932501604792807698682202630624231328096621301244488861126806955972365993409266953597115151941631 rfl
  have hInt119 : (36293981441712368498385090747712053166750286408435957448165559513659993988896686706345611040429839842468967230332526487224651420188877210267301894206685618906037192207 : Int) * 1099511627776 ≤ (2643681337037 : Int) * 15094729479830408778517004188317393695730498340592314847452002516442041102563128351108978108303542198563738404306779205846225028198665068039110656000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 773051148359679304299775743255642421772374357191219344480899999229536170061523558301279426100911574332410307685477961357363901391709095673117246733046402884848058368 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G038082F01LogY * q11EdgeS004G038082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G038082F01LogY) * q11EdgeS004G038082F01LogP6) / ((1 : Rat) - (q11EdgeS004G038082F01LogY ^ 2))))) + ((q11EdgeS004G038082F01LogUp - q11EdgeS004G038082F01LogDown) / q11EdgeS004G038082F01LogDown)) + ((q11EdgeS004G038082F01LogK : Rat) * L2.hi))) = N3.frac (2643681337037) 1099511627776 := root129_rup_cert (2643681337037 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G038082F01LogPositive.lo = N3.frac (2643681335939) (1099511627776) := rfl
  have hBridge122 : q11EdgeS004G038082F01LogPositive.hi = N3.frac (2643681337037) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (2643681335939 : Int) * 1099511627776 = (2643681335939 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G038082F01LogY * q11EdgeS004G038082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS004G038082F01LogY) * q11EdgeS004G038082F01LogP6) / ((1 : Rat) - (q11EdgeS004G038082F01LogY ^ 2))))) + ((q11EdgeS004G038082F01LogK : Rat) * L2.lo))) = q11EdgeS004G038082F01LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (2643681337037 : Int) * 1099511627776 = (2643681337037 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G038082F01LogY * q11EdgeS004G038082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G038082F01LogY) * q11EdgeS004G038082F01LogP6) / ((1 : Rat) - (q11EdgeS004G038082F01LogY ^ 2))))) + ((q11EdgeS004G038082F01LogUp - q11EdgeS004G038082F01LogDown) / q11EdgeS004G038082F01LogDown)) + ((q11EdgeS004G038082F01LogK : Rat) * L2.hi))) = q11EdgeS004G038082F01LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G038082F01LogValue : QI := ⟨((2643681335939 : Rat) / 1099511627776), ((2643681337037 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G038082F01LogValue_exact : logI q11EdgeS004G038082F01LogArgument = q11EdgeS004G038082F01LogValue := by
  refine q11LogI082_exact q11EdgeS004G038082F01LogArgument q11EdgeS004G038082F01LogK q11EdgeS004G038082F01LogPositive q11EdgeS004G038082F01LogValue q11EdgeS004G038082F01LogK_exact q11EdgeS004G038082F01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G038082F01LogArgument = N3.frac (882986014693910469724443370699346880442361) (79749876526471513328433663506334025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (79749876526471513328433663506334025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 79749876526471513328433663506334024999999 rfl
  have hInt7 : (0 : Int) * 79749876526471513328433663506334025000000 < (882986014693910469724443370699346880442361 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 882986014693910469724443370699346880442360 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G038082F01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G038082F01LogPositive.lo = N3.frac (2643681335939) (1099511627776) := rfl
  have hBridge10 : q11EdgeS004G038082F01LogPositive.hi = N3.frac (2643681337037) (1099511627776) := rfl
  have hBridge11 : q11EdgeS004G038082F01LogValue.lo = N3.frac (2643681335939) (1099511627776) := rfl
  have hBridge12 : q11EdgeS004G038082F01LogValue.hi = N3.frac (2643681337037) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2643681335939 : Int) * 1099511627776 = (2643681335939 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS004G038082F01LogPositive.lo = q11EdgeS004G038082F01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2643681337037 : Int) * 1099511627776 = (2643681337037 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS004G038082F01LogPositive.hi = q11EdgeS004G038082F01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G038082F01AtanMagnitude : Rat := ((892503798483310540981 : Rat) / 293977863770000000000)
def q11EdgeS004G038082F01AtanReduced : Rat := ((293977863770000000000 : Rat) / 892503798483310540981)
def q11EdgeS004G038082F01AtanRatio : Rat := ((283407656596689459019 : Rat) / 3863993057703242163924)
def q11EdgeS004G038082F01AtanDown : Rat := ((80644558407 : Rat) / 1099511627776)
def q11EdgeS004G038082F01AtanUp : Rat := ((10080569801 : Rat) / 137438953472)
def q11EdgeS004G038082F01AtanIndex : Nat := 1
theorem q11EdgeS004G038082F01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G038082F01AtanArgument = q11EdgeS004G038082F01AtanMagnitude := by
  have hBridge1 : q11EdgeS004G038082F01AtanArgument = N3.frac (892503798483310540981) (293977863770000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (293977863770000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 293977863769999999999 rfl
  have hInt5 : (0 : Int) * 293977863770000000000 ≤ (892503798483310540981 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 892503798483310540981 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G038082F01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G038082F01AtanMagnitude = N3.frac (892503798483310540981) (293977863770000000000) := rfl
  have hInt8 : (293977863770000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (293977863770000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (892503798483310540981 : Int) * 293977863770000000000 = (892503798483310540981 : Int) * 293977863770000000000 := rfl
  have hBridge11 : q11EdgeS004G038082F01AtanArgument = q11EdgeS004G038082F01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G038082F01AtanReduced_exact : q11AtanPArg082 q11EdgeS004G038082F01AtanMagnitude = q11EdgeS004G038082F01AtanReduced := by
  have hBridge1 : q11EdgeS004G038082F01AtanMagnitude = N3.frac (892503798483310540981) (293977863770000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (293977863770000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 293977863769999999999 rfl
  have hInt5 : (1 : Int) * 293977863770000000000 < (892503798483310540981 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 598525934713310540980 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G038082F01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (293977863770000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (892503798483310540981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (892503798483310540981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 293977863770000000000 * (892503798483310540981 : Int) = (293977863770000000000 : Int) * 1 * (892503798483310540981 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G038082F01AtanMagnitude) = N3.frac (293977863770000000000) (892503798483310540981) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G038082F01AtanReduced = N3.frac (293977863770000000000) (892503798483310540981) := rfl
  have hInt14 : (892503798483310540981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (892503798483310540981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (293977863770000000000 : Int) * 892503798483310540981 = (293977863770000000000 : Int) * 892503798483310540981 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G038082F01AtanMagnitude) = q11EdgeS004G038082F01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G038082F01AtanIndex_exact : atIdx q11EdgeS004G038082F01AtanReduced = q11EdgeS004G038082F01AtanIndex := by
  have hBridge1 : q11EdgeS004G038082F01AtanReduced = N3.frac (293977863770000000000) (892503798483310540981) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (892503798483310540981 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 892503798483310540980 rfl
  have hInt12 : (1 : Int) * 892503798483310540981 ≤ (293977863770000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1459319111676689459019 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G038082F01AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (892503798483310540981 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 892503798483310540980 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (293977863770000000000 : Int) * 8 < (3 : Int) * 892503798483310540981 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 325688485289931622942 rfl
  have hBridge25 : q11EdgeS004G038082F01AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS004G038082F01AtanIndex]
theorem q11EdgeS004G038082F01AtanRatio_exact : (q11EdgeS004G038082F01AtanReduced - (q11EdgeS004G038082F01AtanIndex : Rat) / 4) / (1 + q11EdgeS004G038082F01AtanReduced * ((q11EdgeS004G038082F01AtanIndex : Rat) / 4)) = q11EdgeS004G038082F01AtanRatio := by
  have hBridge1 : q11EdgeS004G038082F01AtanReduced = N3.frac (293977863770000000000) (892503798483310540981) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS004G038082F01AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS004G038082F01AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS004G038082F01AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G038082F01AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (892503798483310540981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3570015193933242163924 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((293977863770000000000 : Int) * 4 - (1 : Int) * 892503798483310540981) * (3570015193933242163924 : Int) = (283407656596689459019 : Int) * 892503798483310540981 * 4 := rfl
  have hBridge16 : (q11EdgeS004G038082F01AtanReduced - ((q11EdgeS004G038082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (283407656596689459019) (3570015193933242163924) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (892503798483310540981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (892503798483310540981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (293977863770000000000 : Int) * (1 : Int) * (892503798483310540981 : Int) = (73494465942500000000 : Int) * 892503798483310540981 * 4 := rfl
  have hBridge22 : (q11EdgeS004G038082F01AtanReduced * ((q11EdgeS004G038082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (73494465942500000000) (892503798483310540981) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (892503798483310540981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (892503798483310540981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 892503798483310540981 + (73494465942500000000 : Int) * 1) * (892503798483310540981 : Int) = (965998264425810540981 : Int) * 1 * 892503798483310540981 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G038082F01AtanReduced * ((q11EdgeS004G038082F01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (965998264425810540981) (892503798483310540981) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (3570015193933242163924 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (892503798483310540981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3863993057703242163924 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (965998264425810540981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (283407656596689459019 : Int) * 892503798483310540981 * (3863993057703242163924 : Int) = (283407656596689459019 : Int) * 3570015193933242163924 * (965998264425810540981 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G038082F01AtanReduced - ((q11EdgeS004G038082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G038082F01AtanReduced * ((q11EdgeS004G038082F01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (283407656596689459019) (3863993057703242163924) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G038082F01AtanRatio = N3.frac (283407656596689459019) (3863993057703242163924) := rfl
  have hInt35 : (3863993057703242163924 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (3863993057703242163924 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (283407656596689459019 : Int) * 3863993057703242163924 = (283407656596689459019 : Int) * 3863993057703242163924 := rfl
  have hBridge38 : ((q11EdgeS004G038082F01AtanReduced - ((q11EdgeS004G038082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G038082F01AtanReduced * ((q11EdgeS004G038082F01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G038082F01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G038082F01AtanDown_exact : rdn q11EdgeS004G038082F01AtanRatio = q11EdgeS004G038082F01AtanDown := by
  have hBridge1 : q11EdgeS004G038082F01AtanRatio = N3.frac (283407656596689459019) (3863993057703242163924) := rfl
  have hInt2 : 0 < (3863993057703242163924 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (80644558407 : Int) * 3863993057703242163924 ≤ (283407656596689459019 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2616017456927447802676 rfl
  have hInt4 : (283407656596689459019 : Int) * 1099511627776 < ((80644558407 : Int)+1) * 3863993057703242163924 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1247975600775794361247 rfl
  have hBridge5 : (rdn q11EdgeS004G038082F01AtanRatio) = N3.frac (80644558407) 1099511627776 := root129_rdn_cert (80644558407 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G038082F01AtanDown = N3.frac (80644558407) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (80644558407 : Int) * 1099511627776 = (80644558407 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G038082F01AtanRatio) = q11EdgeS004G038082F01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G038082F01AtanUp_exact : rup q11EdgeS004G038082F01AtanRatio = q11EdgeS004G038082F01AtanUp := by
  have hBridge1 : q11EdgeS004G038082F01AtanRatio = N3.frac (283407656596689459019) (3863993057703242163924) := rfl
  have hInt2 : 0 < (3863993057703242163924 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((80644558408 : Int)-1) * 3863993057703242163924 < (283407656596689459019 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2616017456927447802675 rfl
  have hInt4 : (283407656596689459019 : Int) * 1099511627776 ≤ (80644558408 : Int) * 3863993057703242163924 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1247975600775794361248 rfl
  have hBridge5 : (rup q11EdgeS004G038082F01AtanRatio) = N3.frac (80644558408) 1099511627776 := root129_rup_cert (80644558408 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G038082F01AtanUp = N3.frac (10080569801) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (80644558408 : Int) * 137438953472 = (10080569801 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G038082F01AtanRatio) = q11EdgeS004G038082F01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G038082F01AtanH0 : Rat := ((141769884918573472835684414602784925930009722021182916222728483119888206112513624343507577243679167320742406308823797804491 : Rat) / (55 * 2 ^ 400))
def q11EdgeS004G038082F01AtanH1 : Rat := ((117101542614453542685236961194410137743687918365661066653494114502160544852586577504792744420546383 : Rat) / (165 * 2 ^ 320))
def q11EdgeS004G038082F01AtanH2 : Rat := ((19360947133434839741218106157038221408589202582221701934243628372115355051 : Rat) / (55 * 2 ^ 240))
def q11EdgeS004G038082F01AtanH3 : Rat := ((16009547711238367423470920563504651652247630805671 : Rat) / (77 * 2 ^ 160))
def q11EdgeS004G038082F01AtanH4 : Rat := ((13239652112554980612369095 : Rat) / (99 * 2 ^ 80))
def q11EdgeS004G038082F01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G038082F01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G038082F01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G038082F01AtanP1 : Rat := ((6503544800660034377649 : Rat) / (1 * 2 ^ 80))
def q11EdgeS004G038082F01AtanP2 : Rat := ((42296094974192166289596425730078502750767201 : Rat) / (1 * 2 ^ 160))
def q11EdgeS004G038082F01AtanP3 : Rat := ((275074548557630473996714051848923144516664941097121164069316690449 : Rat) / (1 * 2 ^ 240))
def q11EdgeS004G038082F01AtanP4 : Rat := ((1788959650065883827947180149503532539004121896476377672859047012514841477277194097374401 : Rat) / (1 * 2 ^ 320))
def q11EdgeS004G038082F01AtanP5 : Rat := ((11634579230776573295920386590193172468893105014103690751345075874531832225774879939400523857786289068979163249 : Rat) / (1 * 2 ^ 400))
def q11EdgeS004G038082F01AtanP6 : Rat := ((75666007264184205482295488124982182879282550667522766026609492102034954270897948692891597390161879384474828344873928846802487821601 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS004G038082F01AtanH6_exact : hsum (-q11EdgeS004G038082F01AtanDown ^ 2) 6 0 = q11EdgeS004G038082F01AtanH6 := by
  have hBridge1 : q11EdgeS004G038082F01AtanDown = N3.frac (80644558407) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (80644558407 : Int) * (80644558407 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6503544800660034377649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G038082F01AtanDown * q11EdgeS004G038082F01AtanDown) = N3.frac (6503544800660034377649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G038082F01AtanDown ^ 2) = (q11EdgeS004G038082F01AtanDown * q11EdgeS004G038082F01AtanDown) := pow_two q11EdgeS004G038082F01AtanDown
  have hBridge8 : (q11EdgeS004G038082F01AtanDown ^ 2) = N3.frac (6503544800660034377649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G038082F01AtanDown ^ 2)) = N3.frac (-6503544800660034377649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6503544800660034377649) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G038082F01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G038082F01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G038082F01AtanH5_exact : hsum (-q11EdgeS004G038082F01AtanDown ^ 2) 5 1 = q11EdgeS004G038082F01AtanH5 := by
  have hBridge1 : q11EdgeS004G038082F01AtanDown = N3.frac (80644558407) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (80644558407 : Int) * (80644558407 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6503544800660034377649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G038082F01AtanDown * q11EdgeS004G038082F01AtanDown) = N3.frac (6503544800660034377649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G038082F01AtanDown ^ 2) = (q11EdgeS004G038082F01AtanDown * q11EdgeS004G038082F01AtanDown) := pow_two q11EdgeS004G038082F01AtanDown
  have hBridge8 : (q11EdgeS004G038082F01AtanDown ^ 2) = N3.frac (6503544800660034377649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G038082F01AtanDown ^ 2)) = N3.frac (-6503544800660034377649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6503544800660034377649) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G038082F01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G038082F01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-6503544800660034377649 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G038082F01AtanDown ^ 2)) * q11EdgeS004G038082F01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G038082F01AtanDown ^ 2)) * q11EdgeS004G038082F01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G038082F01AtanDown ^ 2)) * q11EdgeS004G038082F01AtanH6)) = q11EdgeS004G038082F01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G038082F01AtanDown ^ 2) 5 0 q11EdgeS004G038082F01AtanH6 q11EdgeS004G038082F01AtanH5 q11EdgeS004G038082F01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_7a2f6e5a89308a32 : q11EdgeS004G038082F01AtanH4 = N3.frac (13239652112554980612369095) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G038082F01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G038082F01AtanH4_exact : hsum (-q11EdgeS004G038082F01AtanDown ^ 2) 4 2 = q11EdgeS004G038082F01AtanH4 := by
  have hBridge1 : q11EdgeS004G038082F01AtanDown = N3.frac (80644558407) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (80644558407 : Int) * (80644558407 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6503544800660034377649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G038082F01AtanDown * q11EdgeS004G038082F01AtanDown) = N3.frac (6503544800660034377649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G038082F01AtanDown ^ 2) = (q11EdgeS004G038082F01AtanDown * q11EdgeS004G038082F01AtanDown) := pow_two q11EdgeS004G038082F01AtanDown
  have hBridge8 : (q11EdgeS004G038082F01AtanDown ^ 2) = N3.frac (6503544800660034377649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G038082F01AtanDown ^ 2)) = N3.frac (-6503544800660034377649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6503544800660034377649) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G038082F01AtanH4 = N3.frac (13239652112554980612369095) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_7a2f6e5a89308a32
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G038082F01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-6503544800660034377649 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-6503544800660034377649 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G038082F01AtanDown ^ 2)) * q11EdgeS004G038082F01AtanH5) = N3.frac (-6503544800660034377649) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-6503544800660034377649 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13239652112554980612369095 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G038082F01AtanDown ^ 2)) * q11EdgeS004G038082F01AtanH5)) = N3.frac (13239652112554980612369095) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13239652112554980612369095 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13239652112554980612369095 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G038082F01AtanDown ^ 2)) * q11EdgeS004G038082F01AtanH5)) = q11EdgeS004G038082F01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G038082F01AtanDown ^ 2) 4 1 q11EdgeS004G038082F01AtanH5 q11EdgeS004G038082F01AtanH4 q11EdgeS004G038082F01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_0b2bba3bf7ff7d8f : q11EdgeS004G038082F01AtanH3 = N3.frac (16009547711238367423470920563504651652247630805671) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G038082F01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G038082F01AtanH3_exact : hsum (-q11EdgeS004G038082F01AtanDown ^ 2) 3 3 = q11EdgeS004G038082F01AtanH3 := by
  have hBridge1 : q11EdgeS004G038082F01AtanDown = N3.frac (80644558407) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (80644558407 : Int) * (80644558407 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6503544800660034377649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G038082F01AtanDown * q11EdgeS004G038082F01AtanDown) = N3.frac (6503544800660034377649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G038082F01AtanDown ^ 2) = (q11EdgeS004G038082F01AtanDown * q11EdgeS004G038082F01AtanDown) := pow_two q11EdgeS004G038082F01AtanDown
  have hBridge8 : (q11EdgeS004G038082F01AtanDown ^ 2) = N3.frac (6503544800660034377649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G038082F01AtanDown ^ 2)) = N3.frac (-6503544800660034377649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6503544800660034377649) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G038082F01AtanH3 = N3.frac (16009547711238367423470920563504651652247630805671) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_0b2bba3bf7ff7d8f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G038082F01AtanH4 = N3.frac (13239652112554980612369095) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_7a2f6e5a89308a32
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-6503544800660034377649 : Int) * (13239652112554980612369095 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-9567185628794953824230370910637366281089595295 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G038082F01AtanDown ^ 2)) * q11EdgeS004G038082F01AtanH4) = N3.frac (-9567185628794953824230370910637366281089595295) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-9567185628794953824230370910637366281089595295 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16009547711238367423470920563504651652247630805671 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G038082F01AtanDown ^ 2)) * q11EdgeS004G038082F01AtanH4)) = N3.frac (16009547711238367423470920563504651652247630805671) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16009547711238367423470920563504651652247630805671 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16009547711238367423470920563504651652247630805671 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G038082F01AtanDown ^ 2)) * q11EdgeS004G038082F01AtanH4)) = q11EdgeS004G038082F01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G038082F01AtanDown ^ 2) 3 2 q11EdgeS004G038082F01AtanH4 q11EdgeS004G038082F01AtanH3 q11EdgeS004G038082F01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_c212a54466b72f3d : q11EdgeS004G038082F01AtanH2 = N3.frac (19360947133434839741218106157038221408589202582221701934243628372115355051) (((55 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G038082F01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G038082F01AtanH2_exact : hsum (-q11EdgeS004G038082F01AtanDown ^ 2) 2 4 = q11EdgeS004G038082F01AtanH2 := by
  have hBridge1 : q11EdgeS004G038082F01AtanDown = N3.frac (80644558407) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (80644558407 : Int) * (80644558407 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6503544800660034377649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G038082F01AtanDown * q11EdgeS004G038082F01AtanDown) = N3.frac (6503544800660034377649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G038082F01AtanDown ^ 2) = (q11EdgeS004G038082F01AtanDown * q11EdgeS004G038082F01AtanDown) := pow_two q11EdgeS004G038082F01AtanDown
  have hBridge8 : (q11EdgeS004G038082F01AtanDown ^ 2) = N3.frac (6503544800660034377649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G038082F01AtanDown ^ 2)) = N3.frac (-6503544800660034377649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6503544800660034377649) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G038082F01AtanH2 = N3.frac (19360947133434839741218106157038221408589202582221701934243628372115355051) (((55 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_c212a54466b72f3d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G038082F01AtanH3 = N3.frac (16009547711238367423470920563504651652247630805671) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_0b2bba3bf7ff7d8f
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((11 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-6503544800660034377649 : Int) * (16009547711238367423470920563504651652247630805671 : Int) * (((11 * 2 ^ 240 : Nat) : Int) : Int) = (-14874115825477576839633270226776453102624056682021321018807968420692497 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G038082F01AtanDown ^ 2)) * q11EdgeS004G038082F01AtanH3) = N3.frac (-14874115825477576839633270226776453102624056682021321018807968420692497) (((11 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((55 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 240 : Nat) : Int) + (-14874115825477576839633270226776453102624056682021321018807968420692497 : Int) * 5) * (((55 * 2 ^ 240 : Nat) : Int) : Int) = (19360947133434839741218106157038221408589202582221701934243628372115355051 : Int) * 5 * ((11 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G038082F01AtanDown ^ 2)) * q11EdgeS004G038082F01AtanH3)) = N3.frac (19360947133434839741218106157038221408589202582221701934243628372115355051) (((55 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((55 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt31 : (((55 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt32 : (19360947133434839741218106157038221408589202582221701934243628372115355051 : Int) * ((55 * 2 ^ 240 : Nat) : Int) = (19360947133434839741218106157038221408589202582221701934243628372115355051 : Int) * ((55 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G038082F01AtanDown ^ 2)) * q11EdgeS004G038082F01AtanH3)) = q11EdgeS004G038082F01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G038082F01AtanDown ^ 2) 2 3 q11EdgeS004G038082F01AtanH3 q11EdgeS004G038082F01AtanH2 q11EdgeS004G038082F01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_c4f86c6cecfd138a : q11EdgeS004G038082F01AtanH1 = N3.frac (117101542614453542685236961194410137743687918365661066653494114502160544852586577504792744420546383) (((165 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G038082F01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G038082F01AtanH1_exact : hsum (-q11EdgeS004G038082F01AtanDown ^ 2) 1 5 = q11EdgeS004G038082F01AtanH1 := by
  have hBridge1 : q11EdgeS004G038082F01AtanDown = N3.frac (80644558407) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (80644558407 : Int) * (80644558407 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6503544800660034377649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G038082F01AtanDown * q11EdgeS004G038082F01AtanDown) = N3.frac (6503544800660034377649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G038082F01AtanDown ^ 2) = (q11EdgeS004G038082F01AtanDown * q11EdgeS004G038082F01AtanDown) := pow_two q11EdgeS004G038082F01AtanDown
  have hBridge8 : (q11EdgeS004G038082F01AtanDown ^ 2) = N3.frac (6503544800660034377649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G038082F01AtanDown ^ 2)) = N3.frac (-6503544800660034377649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6503544800660034377649) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G038082F01AtanH1 = N3.frac (117101542614453542685236961194410137743687918365661066653494114502160544852586577504792744420546383) (((165 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_c4f86c6cecfd138a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G038082F01AtanH2 = N3.frac (19360947133434839741218106157038221408589202582221701934243628372115355051) (((55 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_c212a54466b72f3d
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((55 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt22 : (((55 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt23 : (-6503544800660034377649 : Int) * (19360947133434839741218106157038221408589202582221701934243628372115355051 : Int) * (((55 * 2 ^ 320 : Nat) : Int) : Int) = (-125914787065503948829744214971742853153610121318278564531057976020513355116217582156723453655099 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((55 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G038082F01AtanDown ^ 2)) * q11EdgeS004G038082F01AtanH2) = N3.frac (-125914787065503948829744214971742853153610121318278564531057976020513355116217582156723453655099) (((55 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((55 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt27 : (((165 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt28 : ((1 : Int) * ((55 * 2 ^ 320 : Nat) : Int) + (-125914787065503948829744214971742853153610121318278564531057976020513355116217582156723453655099 : Int) * 3) * (((165 * 2 ^ 320 : Nat) : Int) : Int) = (117101542614453542685236961194410137743687918365661066653494114502160544852586577504792744420546383 : Int) * 3 * ((55 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G038082F01AtanDown ^ 2)) * q11EdgeS004G038082F01AtanH2)) = N3.frac (117101542614453542685236961194410137743687918365661066653494114502160544852586577504792744420546383) (((165 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((165 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt31 : (((165 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt32 : (117101542614453542685236961194410137743687918365661066653494114502160544852586577504792744420546383 : Int) * ((165 * 2 ^ 320 : Nat) : Int) = (117101542614453542685236961194410137743687918365661066653494114502160544852586577504792744420546383 : Int) * ((165 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G038082F01AtanDown ^ 2)) * q11EdgeS004G038082F01AtanH2)) = q11EdgeS004G038082F01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G038082F01AtanDown ^ 2) 1 4 q11EdgeS004G038082F01AtanH2 q11EdgeS004G038082F01AtanH1 q11EdgeS004G038082F01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_881cd75c054a6251 : q11EdgeS004G038082F01AtanH0 = N3.frac (141769884918573472835684414602784925930009722021182916222728483119888206112513624343507577243679167320742406308823797804491) (((55 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G038082F01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G038082F01AtanH0_exact : hsum (-q11EdgeS004G038082F01AtanDown ^ 2) 0 6 = q11EdgeS004G038082F01AtanH0 := by
  have hBridge1 : q11EdgeS004G038082F01AtanDown = N3.frac (80644558407) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (80644558407 : Int) * (80644558407 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6503544800660034377649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G038082F01AtanDown * q11EdgeS004G038082F01AtanDown) = N3.frac (6503544800660034377649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G038082F01AtanDown ^ 2) = (q11EdgeS004G038082F01AtanDown * q11EdgeS004G038082F01AtanDown) := pow_two q11EdgeS004G038082F01AtanDown
  have hBridge8 : (q11EdgeS004G038082F01AtanDown ^ 2) = N3.frac (6503544800660034377649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G038082F01AtanDown ^ 2)) = N3.frac (-6503544800660034377649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6503544800660034377649) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G038082F01AtanH0 = N3.frac (141769884918573472835684414602784925930009722021182916222728483119888206112513624343507577243679167320742406308823797804491) (((55 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_881cd75c054a6251
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G038082F01AtanH1 = N3.frac (117101542614453542685236961194410137743687918365661066653494114502160544852586577504792744420546383) (((165 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_c4f86c6cecfd138a
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((165 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt22 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt23 : (-6503544800660034377649 : Int) * (117101542614453542685236961194410137743687918365661066653494114502160544852586577504792744420546383 : Int) * (((55 * 2 ^ 400 : Nat) : Int) : Int) = (-253858376206499595391139857380727158124096584424376982957781489847413098412641361122917186728413408232268149677314331189 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((165 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G038082F01AtanDown ^ 2)) * q11EdgeS004G038082F01AtanH1) = N3.frac (-253858376206499595391139857380727158124096584424376982957781489847413098412641361122917186728413408232268149677314331189) (((55 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt27 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt28 : ((1 : Int) * ((55 * 2 ^ 400 : Nat) : Int) + (-253858376206499595391139857380727158124096584424376982957781489847413098412641361122917186728413408232268149677314331189 : Int) * 1) * (((55 * 2 ^ 400 : Nat) : Int) : Int) = (141769884918573472835684414602784925930009722021182916222728483119888206112513624343507577243679167320742406308823797804491 : Int) * 1 * ((55 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G038082F01AtanDown ^ 2)) * q11EdgeS004G038082F01AtanH1)) = N3.frac (141769884918573472835684414602784925930009722021182916222728483119888206112513624343507577243679167320742406308823797804491) (((55 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt31 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt32 : (141769884918573472835684414602784925930009722021182916222728483119888206112513624343507577243679167320742406308823797804491 : Int) * ((55 * 2 ^ 400 : Nat) : Int) = (141769884918573472835684414602784925930009722021182916222728483119888206112513624343507577243679167320742406308823797804491 : Int) * ((55 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G038082F01AtanDown ^ 2)) * q11EdgeS004G038082F01AtanH1)) = q11EdgeS004G038082F01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G038082F01AtanDown ^ 2) 0 5 q11EdgeS004G038082F01AtanH1 q11EdgeS004G038082F01AtanH0 q11EdgeS004G038082F01AtanH1_exact hBridge33
theorem q11EdgeS004G038082F01AtanP0_exact : (q11EdgeS004G038082F01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G038082F01AtanP0 := by
  have hBridge1 : q11EdgeS004G038082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G038082F01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_eeff39a62e34175a : q11EdgeS004G038082F01AtanP1 = N3.frac (6503544800660034377649) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G038082F01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G038082F01AtanP1_exact : (q11EdgeS004G038082F01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G038082F01AtanP1 := by
  have hBridge1 : q11EdgeS004G038082F01AtanP1 = N3.frac (6503544800660034377649) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_eeff39a62e34175a
  have hBridge2 : q11EdgeS004G038082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G038082F01AtanDown = N3.frac (80644558407) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (80644558407 : Int) * (80644558407 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6503544800660034377649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G038082F01AtanDown * q11EdgeS004G038082F01AtanDown) = N3.frac (6503544800660034377649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G038082F01AtanDown ^ 2) = (q11EdgeS004G038082F01AtanDown * q11EdgeS004G038082F01AtanDown) := pow_two q11EdgeS004G038082F01AtanDown
  have hBridge10 : (q11EdgeS004G038082F01AtanDown ^ 2) = N3.frac (6503544800660034377649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (6503544800660034377649 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6503544800660034377649 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G038082F01AtanP0 * (q11EdgeS004G038082F01AtanDown ^ 2)) = N3.frac (6503544800660034377649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6503544800660034377649 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (6503544800660034377649 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G038082F01AtanP0 * (q11EdgeS004G038082F01AtanDown ^ 2)) = q11EdgeS004G038082F01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G038082F01AtanDown ^ 2) 0 q11EdgeS004G038082F01AtanP0 q11EdgeS004G038082F01AtanP1 q11EdgeS004G038082F01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_fa6fa2d1ae4d9e9d : q11EdgeS004G038082F01AtanP2 = N3.frac (42296094974192166289596425730078502750767201) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G038082F01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G038082F01AtanP2_exact : (q11EdgeS004G038082F01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G038082F01AtanP2 := by
  have hBridge1 : q11EdgeS004G038082F01AtanP2 = N3.frac (42296094974192166289596425730078502750767201) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_fa6fa2d1ae4d9e9d
  have hBridge2 : q11EdgeS004G038082F01AtanP1 = N3.frac (6503544800660034377649) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_eeff39a62e34175a
  have hBridge3 : q11EdgeS004G038082F01AtanDown = N3.frac (80644558407) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (80644558407 : Int) * (80644558407 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6503544800660034377649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G038082F01AtanDown * q11EdgeS004G038082F01AtanDown) = N3.frac (6503544800660034377649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G038082F01AtanDown ^ 2) = (q11EdgeS004G038082F01AtanDown * q11EdgeS004G038082F01AtanDown) := pow_two q11EdgeS004G038082F01AtanDown
  have hBridge10 : (q11EdgeS004G038082F01AtanDown ^ 2) = N3.frac (6503544800660034377649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6503544800660034377649 : Int) * (6503544800660034377649 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (42296094974192166289596425730078502750767201 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G038082F01AtanP1 * (q11EdgeS004G038082F01AtanDown ^ 2)) = N3.frac (42296094974192166289596425730078502750767201) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (42296094974192166289596425730078502750767201 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (42296094974192166289596425730078502750767201 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G038082F01AtanP1 * (q11EdgeS004G038082F01AtanDown ^ 2)) = q11EdgeS004G038082F01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G038082F01AtanDown ^ 2) 1 q11EdgeS004G038082F01AtanP1 q11EdgeS004G038082F01AtanP2 q11EdgeS004G038082F01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_36868967ea1960b2 : q11EdgeS004G038082F01AtanP3 = N3.frac (275074548557630473996714051848923144516664941097121164069316690449) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G038082F01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G038082F01AtanP3_exact : (q11EdgeS004G038082F01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G038082F01AtanP3 := by
  have hBridge1 : q11EdgeS004G038082F01AtanP3 = N3.frac (275074548557630473996714051848923144516664941097121164069316690449) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_36868967ea1960b2
  have hBridge2 : q11EdgeS004G038082F01AtanP2 = N3.frac (42296094974192166289596425730078502750767201) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_fa6fa2d1ae4d9e9d
  have hBridge3 : q11EdgeS004G038082F01AtanDown = N3.frac (80644558407) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (80644558407 : Int) * (80644558407 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6503544800660034377649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G038082F01AtanDown * q11EdgeS004G038082F01AtanDown) = N3.frac (6503544800660034377649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G038082F01AtanDown ^ 2) = (q11EdgeS004G038082F01AtanDown * q11EdgeS004G038082F01AtanDown) := pow_two q11EdgeS004G038082F01AtanDown
  have hBridge10 : (q11EdgeS004G038082F01AtanDown ^ 2) = N3.frac (6503544800660034377649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (42296094974192166289596425730078502750767201 : Int) * (6503544800660034377649 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (275074548557630473996714051848923144516664941097121164069316690449 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G038082F01AtanP2 * (q11EdgeS004G038082F01AtanDown ^ 2)) = N3.frac (275074548557630473996714051848923144516664941097121164069316690449) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (275074548557630473996714051848923144516664941097121164069316690449 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (275074548557630473996714051848923144516664941097121164069316690449 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G038082F01AtanP2 * (q11EdgeS004G038082F01AtanDown ^ 2)) = q11EdgeS004G038082F01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G038082F01AtanDown ^ 2) 2 q11EdgeS004G038082F01AtanP2 q11EdgeS004G038082F01AtanP3 q11EdgeS004G038082F01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_cd7dd2103b284060 : q11EdgeS004G038082F01AtanP4 = N3.frac (1788959650065883827947180149503532539004121896476377672859047012514841477277194097374401) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G038082F01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G038082F01AtanP4_exact : (q11EdgeS004G038082F01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G038082F01AtanP4 := by
  have hBridge1 : q11EdgeS004G038082F01AtanP4 = N3.frac (1788959650065883827947180149503532539004121896476377672859047012514841477277194097374401) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_cd7dd2103b284060
  have hBridge2 : q11EdgeS004G038082F01AtanP3 = N3.frac (275074548557630473996714051848923144516664941097121164069316690449) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_36868967ea1960b2
  have hBridge3 : q11EdgeS004G038082F01AtanDown = N3.frac (80644558407) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (80644558407 : Int) * (80644558407 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6503544800660034377649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G038082F01AtanDown * q11EdgeS004G038082F01AtanDown) = N3.frac (6503544800660034377649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G038082F01AtanDown ^ 2) = (q11EdgeS004G038082F01AtanDown * q11EdgeS004G038082F01AtanDown) := pow_two q11EdgeS004G038082F01AtanDown
  have hBridge10 : (q11EdgeS004G038082F01AtanDown ^ 2) = N3.frac (6503544800660034377649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (275074548557630473996714051848923144516664941097121164069316690449 : Int) * (6503544800660034377649 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (1788959650065883827947180149503532539004121896476377672859047012514841477277194097374401 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G038082F01AtanP3 * (q11EdgeS004G038082F01AtanDown ^ 2)) = N3.frac (1788959650065883827947180149503532539004121896476377672859047012514841477277194097374401) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1788959650065883827947180149503532539004121896476377672859047012514841477277194097374401 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (1788959650065883827947180149503532539004121896476377672859047012514841477277194097374401 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G038082F01AtanP3 * (q11EdgeS004G038082F01AtanDown ^ 2)) = q11EdgeS004G038082F01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G038082F01AtanDown ^ 2) 3 q11EdgeS004G038082F01AtanP3 q11EdgeS004G038082F01AtanP4 q11EdgeS004G038082F01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_87781a34d45a45d6 : q11EdgeS004G038082F01AtanP5 = N3.frac (11634579230776573295920386590193172468893105014103690751345075874531832225774879939400523857786289068979163249) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G038082F01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G038082F01AtanP5_exact : (q11EdgeS004G038082F01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G038082F01AtanP5 := by
  have hBridge1 : q11EdgeS004G038082F01AtanP5 = N3.frac (11634579230776573295920386590193172468893105014103690751345075874531832225774879939400523857786289068979163249) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_87781a34d45a45d6
  have hBridge2 : q11EdgeS004G038082F01AtanP4 = N3.frac (1788959650065883827947180149503532539004121896476377672859047012514841477277194097374401) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_cd7dd2103b284060
  have hBridge3 : q11EdgeS004G038082F01AtanDown = N3.frac (80644558407) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (80644558407 : Int) * (80644558407 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6503544800660034377649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G038082F01AtanDown * q11EdgeS004G038082F01AtanDown) = N3.frac (6503544800660034377649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G038082F01AtanDown ^ 2) = (q11EdgeS004G038082F01AtanDown * q11EdgeS004G038082F01AtanDown) := pow_two q11EdgeS004G038082F01AtanDown
  have hBridge10 : (q11EdgeS004G038082F01AtanDown ^ 2) = N3.frac (6503544800660034377649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1788959650065883827947180149503532539004121896476377672859047012514841477277194097374401 : Int) * (6503544800660034377649 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (11634579230776573295920386590193172468893105014103690751345075874531832225774879939400523857786289068979163249 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G038082F01AtanP4 * (q11EdgeS004G038082F01AtanDown ^ 2)) = N3.frac (11634579230776573295920386590193172468893105014103690751345075874531832225774879939400523857786289068979163249) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (11634579230776573295920386590193172468893105014103690751345075874531832225774879939400523857786289068979163249 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (11634579230776573295920386590193172468893105014103690751345075874531832225774879939400523857786289068979163249 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G038082F01AtanP4 * (q11EdgeS004G038082F01AtanDown ^ 2)) = q11EdgeS004G038082F01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G038082F01AtanDown ^ 2) 4 q11EdgeS004G038082F01AtanP4 q11EdgeS004G038082F01AtanP5 q11EdgeS004G038082F01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_f6a366192c161c02 : q11EdgeS004G038082F01AtanP6 = N3.frac (75666007264184205482295488124982182879282550667522766026609492102034954270897948692891597390161879384474828344873928846802487821601) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS004G038082F01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G038082F01AtanP6_exact : (q11EdgeS004G038082F01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G038082F01AtanP6 := by
  have hBridge1 : q11EdgeS004G038082F01AtanP6 = N3.frac (75666007264184205482295488124982182879282550667522766026609492102034954270897948692891597390161879384474828344873928846802487821601) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_f6a366192c161c02
  have hBridge2 : q11EdgeS004G038082F01AtanP5 = N3.frac (11634579230776573295920386590193172468893105014103690751345075874531832225774879939400523857786289068979163249) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_87781a34d45a45d6
  have hBridge3 : q11EdgeS004G038082F01AtanDown = N3.frac (80644558407) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (80644558407 : Int) * (80644558407 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6503544800660034377649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G038082F01AtanDown * q11EdgeS004G038082F01AtanDown) = N3.frac (6503544800660034377649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G038082F01AtanDown ^ 2) = (q11EdgeS004G038082F01AtanDown * q11EdgeS004G038082F01AtanDown) := pow_two q11EdgeS004G038082F01AtanDown
  have hBridge10 : (q11EdgeS004G038082F01AtanDown ^ 2) = N3.frac (6503544800660034377649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (11634579230776573295920386590193172468893105014103690751345075874531832225774879939400523857786289068979163249 : Int) * (6503544800660034377649 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (75666007264184205482295488124982182879282550667522766026609492102034954270897948692891597390161879384474828344873928846802487821601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G038082F01AtanP5 * (q11EdgeS004G038082F01AtanDown ^ 2)) = N3.frac (75666007264184205482295488124982182879282550667522766026609492102034954270897948692891597390161879384474828344873928846802487821601) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (75666007264184205482295488124982182879282550667522766026609492102034954270897948692891597390161879384474828344873928846802487821601 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (75666007264184205482295488124982182879282550667522766026609492102034954270897948692891597390161879384474828344873928846802487821601 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G038082F01AtanP5 * (q11EdgeS004G038082F01AtanDown ^ 2)) = q11EdgeS004G038082F01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G038082F01AtanDown ^ 2) 5 q11EdgeS004G038082F01AtanP5 q11EdgeS004G038082F01AtanP6 q11EdgeS004G038082F01AtanP5_exact hBridge19
def q11EdgeS004G038082F01AtanSeries : QI := ⟨((179680960463971256501531024346822600519700611825006968062000210849607739956019455076050013435492112074850445380815134461495952162902260838215675277166761312671 : Rat) / (715 * 2 ^ 520)), ((179680960466203977940698605301098647164493343780679150426285297149891749043646816217244203904287737980971301688423823395893140641588839268618641822045241245281 : Rat) / (715 * 2 ^ 520))⟩
def q11EdgeS004G038082F01AtanShifted : QI := ⟨((74472337847701367725366319769519222713983963402068316812135770050206069590403627938027446119695856546058815589722576274589521038941544404329146787184766663684470678820141423 : Rat) / (68187713623046875 * 2 ^ 520)), ((74472337847914296635056786772508937583578994284619069310250616521981741783486857242771389700792977783183114300610640558075501582205121602729597376011735556061941690003703441 : Rat) / (68187713623046875 * 2 ^ 520))⟩
def q11EdgeS004G038082F01AtanPositive : QI := ⟨((293168503080030099078799858114243418875618351968268653830825293425202657489286184862127117405554440494383184524752106972245597075885864038653002179204374668437818940665280879 : Rat) / (68187713623046875 * 2 ^ 520)), ((293168503080243027989660562259556004463743098167435273025857589428438725344609690830965428818866232884878252293646681991913019608725043962439247937246497588831854900462044817 : Rat) / (68187713623046875 * 2 ^ 520))⟩
def q11EdgeS004G038082F01AtanValue : QI := ⟨((688625763053 : Rat) / 549755813888), ((344312881527 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_2dcf3c93fcc437ba : q11EdgeS004G038082F01AtanSeries.lo = N3.frac (179680960463971256501531024346822600519700611825006968062000210849607739956019455076050013435492112074850445380815134461495952162902260838215675277166761312671) (((715 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G038082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_468671fa89f4e912 : q11EdgeS004G038082F01AtanSeries.hi = N3.frac (179680960466203977940698605301098647164493343780679150426285297149891749043646816217244203904287737980971301688423823395893140641588839268618641822045241245281) (((715 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G038082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G038082F01AtanSeries_exact : atser q11EdgeS004G038082F01AtanRatio = q11EdgeS004G038082F01AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G038082F01AtanRatio q11EdgeS004G038082F01AtanDown q11EdgeS004G038082F01AtanUp q11EdgeS004G038082F01AtanH0 q11EdgeS004G038082F01AtanP6 q11EdgeS004G038082F01AtanSeries
    q11EdgeS004G038082F01AtanDown_exact q11EdgeS004G038082F01AtanUp_exact q11EdgeS004G038082F01AtanH0_exact q11EdgeS004G038082F01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G038082F01AtanDown = N3.frac (80644558407) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G038082F01AtanUp = N3.frac (10080569801) (137438953472) := rfl
  have hBridge6 : q11EdgeS004G038082F01AtanH0 = N3.frac (141769884918573472835684414602784925930009722021182916222728483119888206112513624343507577243679167320742406308823797804491) (((55 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_881cd75c054a6251
  have hBridge7 : q11EdgeS004G038082F01AtanP6 = N3.frac (75666007264184205482295488124982182879282550667522766026609492102034954270897948692891597390161879384474828344873928846802487821601) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_f6a366192c161c02
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (80644558407 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 80644558407 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS004G038082F01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt14 : (((55 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt15 : (80644558407 : Int) * (141769884918573472835684414602784925930009722021182916222728483119888206112513624343507577243679167320742406308823797804491 : Int) * (((55 * 2 ^ 440 : Nat) : Int) : Int) = (11432969764669566869218179687253892664021837821615119778554414977864338021151059391953253844274948680566736688173666041515832816405837 : Int) * 1099511627776 * ((55 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G038082F01AtanDown * q11EdgeS004G038082F01AtanH0) = N3.frac (11432969764669566869218179687253892664021837821615119778554414977864338021151059391953253844274948680566736688173666041515832816405837) (((55 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (80644558407 : Int) * (75666007264184205482295488124982182879282550667522766026609492102034954270897948692891597390161879384474828344873928846802487821601 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (6102051742240989438223868096527700563042657087562976542835104502003163073255003723700385731450438449206169503479484693937525384322008040749607 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS004G038082F01AtanDown * q11EdgeS004G038082F01AtanP6) = N3.frac (6102051742240989438223868096527700563042657087562976542835104502003163073255003723700385731450438449206169503479484693937525384322008040749607) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (6102051742240989438223868096527700563042657087562976542835104502003163073255003723700385731450438449206169503479484693937525384322008040749607 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (6102051742240989438223868096527700563042657087562976542835104502003163073255003723700385731450438449206169503479484693937525384322008040749607 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS004G038082F01AtanDown * q11EdgeS004G038082F01AtanP6) / (13 : Rat)) = N3.frac (6102051742240989438223868096527700563042657087562976542835104502003163073255003723700385731450438449206169503479484693937525384322008040749607) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((55 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt32 : ((11432969764669566869218179687253892664021837821615119778554414977864338021151059391953253844274948680566736688173666041515832816405837 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (6102051742240989438223868096527700563042657087562976542835104502003163073255003723700385731450438449206169503479484693937525384322008040749607 : Int) * ((55 * 2 ^ 440 : Nat) : Int)) * (((715 * 2 ^ 520 : Nat) : Int) : Int) = (179680960463971256501531024346822600519700611825006968062000210849607739956019455076050013435492112074850445380815134461495952162902260838215675277166761312671 : Int) * ((55 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS004G038082F01AtanDown * q11EdgeS004G038082F01AtanH0) - ((q11EdgeS004G038082F01AtanDown * q11EdgeS004G038082F01AtanP6) / (13 : Rat))) = N3.frac (179680960463971256501531024346822600519700611825006968062000210849607739956019455076050013435492112074850445380815134461495952162902260838215675277166761312671) (((715 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((55 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt37 : ((11432969764669566869218179687253892664021837821615119778554414977864338021151059391953253844274948680566736688173666041515832816405837 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (6102051742240989438223868096527700563042657087562976542835104502003163073255003723700385731450438449206169503479484693937525384322008040749607 : Int) * ((55 * 2 ^ 440 : Nat) : Int)) * (((715 * 2 ^ 520 : Nat) : Int) : Int) = (179680960463971927727222670855660805145191229872068902754279842777027451817514675423988071485901719117280904929044547140141334906218593966007950698051243769441 : Int) * ((55 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS004G038082F01AtanDown * q11EdgeS004G038082F01AtanH0) + ((q11EdgeS004G038082F01AtanDown * q11EdgeS004G038082F01AtanP6) / (13 : Rat))) = N3.frac (179680960463971927727222670855660805145191229872068902754279842777027451817514675423988071485901719117280904929044547140141334906218593966007950698051243769441) (((715 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((10080569801 : Int) * 1099511627776 - (80644558407 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS004G038082F01AtanUp - q11EdgeS004G038082F01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt47 : ((179680960463971927727222670855660805145191229872068902754279842777027451817514675423988071485901719117280904929044547140141334906218593966007950698051243769441 : Int) * 1099511627776 + (1 : Int) * ((715 * 2 ^ 520 : Nat) : Int)) * (((715 * 2 ^ 520 : Nat) : Int) : Int) = (179680960466203977940698605301098647164493343780679150426285297149891749043646816217244203904287737980971301688423823395893140641588839268618641822045241245281 : Int) * ((715 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS004G038082F01AtanDown * q11EdgeS004G038082F01AtanH0) + ((q11EdgeS004G038082F01AtanDown * q11EdgeS004G038082F01AtanP6) / (13 : Rat))) + (q11EdgeS004G038082F01AtanUp - q11EdgeS004G038082F01AtanDown)) = N3.frac (179680960466203977940698605301098647164493343780679150426285297149891749043646816217244203904287737980971301688423823395893140641588839268618641822045241245281) (((715 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS004G038082F01AtanSeries.lo = N3.frac (179680960463971256501531024346822600519700611825006968062000210849607739956019455076050013435492112074850445380815134461495952162902260838215675277166761312671) (((715 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2dcf3c93fcc437ba
  have hBridge52 : q11EdgeS004G038082F01AtanSeries.hi = N3.frac (179680960466203977940698605301098647164493343780679150426285297149891749043646816217244203904287737980971301688423823395893140641588839268618641822045241245281) (((715 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_468671fa89f4e912
  have hInt53 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt54 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt55 : (179680960463971256501531024346822600519700611825006968062000210849607739956019455076050013435492112074850445380815134461495952162902260838215675277166761312671 : Int) * ((715 * 2 ^ 520 : Nat) : Int) = (179680960463971256501531024346822600519700611825006968062000210849607739956019455076050013435492112074850445380815134461495952162902260838215675277166761312671 : Int) * ((715 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS004G038082F01AtanDown * q11EdgeS004G038082F01AtanH0) - ((q11EdgeS004G038082F01AtanDown * q11EdgeS004G038082F01AtanP6) / (13 : Rat))) = q11EdgeS004G038082F01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt58 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt59 : (179680960466203977940698605301098647164493343780679150426285297149891749043646816217244203904287737980971301688423823395893140641588839268618641822045241245281 : Int) * ((715 * 2 ^ 520 : Nat) : Int) = (179680960466203977940698605301098647164493343780679150426285297149891749043646816217244203904287737980971301688423823395893140641588839268618641822045241245281 : Int) * ((715 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS004G038082F01AtanDown * q11EdgeS004G038082F01AtanH0) + ((q11EdgeS004G038082F01AtanDown * q11EdgeS004G038082F01AtanP6) / (13 : Rat))) + (q11EdgeS004G038082F01AtanUp - q11EdgeS004G038082F01AtanDown)) = q11EdgeS004G038082F01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_ca1a055ab89d5845 : q11EdgeS004G038082F01AtanShifted.lo = N3.frac (74472337847701367725366319769519222713983963402068316812135770050206069590403627938027446119695856546058815589722576274589521038941544404329146787184766663684470678820141423) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G038082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a3382c9ee626740a : q11EdgeS004G038082F01AtanShifted.hi = N3.frac (74472337847914296635056786772508937583578994284619069310250616521981741783486857242771389700792977783183114300610640558075501582205121602729597376011735556061941690003703441) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G038082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G038082F01AtanShifted_exact : atanS q11EdgeS004G038082F01AtanReduced = q11EdgeS004G038082F01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G038082F01AtanReduced q11EdgeS004G038082F01AtanRatio q11EdgeS004G038082F01AtanIndex q11EdgeS004G038082F01AtanSeries q11EdgeS004G038082F01AtanShifted
    q11EdgeS004G038082F01AtanIndex_exact q11EdgeS004G038082F01AtanRatio_exact q11EdgeS004G038082F01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G038082F01AtanSeries.lo = N3.frac (179680960463971256501531024346822600519700611825006968062000210849607739956019455076050013435492112074850445380815134461495952162902260838215675277166761312671) (((715 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2dcf3c93fcc437ba
  have hBridge9 : q11EdgeS004G038082F01AtanSeries.hi = N3.frac (179680960466203977940698605301098647164493343780679150426285297149891749043646816217244203904287737980971301688423823395893140641588839268618641822045241245281) (((715 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_468671fa89f4e912
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt12 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt13 : ((244978663126864154172 : Int) * ((715 * 2 ^ 520 : Nat) : Int) + (179680960463971256501531024346822600519700611825006968062000210849607739956019455076050013435492112074850445380815134461495952162902260838215675277166761312671 : Int) * 1000000000000000000000) * (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) = (74472337847701367725366319769519222713983963402068316812135770050206069590403627938027446119695856546058815589722576274589521038941544404329146787184766663684470678820141423 : Int) * 1000000000000000000000 * ((715 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS004G038082F01AtanSeries.lo) = N3.frac (74472337847701367725366319769519222713983963402068316812135770050206069590403627938027446119695856546058815589722576274589521038941544404329146787184766663684470678820141423) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt17 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt18 : ((244978663126864154174 : Int) * ((715 * 2 ^ 520 : Nat) : Int) + (179680960466203977940698605301098647164493343780679150426285297149891749043646816217244203904287737980971301688423823395893140641588839268618641822045241245281 : Int) * 1000000000000000000000) * (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) = (74472337847914296635056786772508937583578994284619069310250616521981741783486857242771389700792977783183114300610640558075501582205121602729597376011735556061941690003703441 : Int) * 1000000000000000000000 * ((715 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS004G038082F01AtanSeries.hi) = N3.frac (74472337847914296635056786772508937583578994284619069310250616521981741783486857242771389700792977783183114300610640558075501582205121602729597376011735556061941690003703441) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G038082F01AtanShifted.lo = N3.frac (74472337847701367725366319769519222713983963402068316812135770050206069590403627938027446119695856546058815589722576274589521038941544404329146787184766663684470678820141423) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ca1a055ab89d5845
  have hBridge21 : q11EdgeS004G038082F01AtanShifted.hi = N3.frac (74472337847914296635056786772508937583578994284619069310250616521981741783486857242771389700792977783183114300610640558075501582205121602729597376011735556061941690003703441) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a3382c9ee626740a
  have hInt22 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt23 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt24 : (74472337847701367725366319769519222713983963402068316812135770050206069590403627938027446119695856546058815589722576274589521038941544404329146787184766663684470678820141423 : Int) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) = (74472337847701367725366319769519222713983963402068316812135770050206069590403627938027446119695856546058815589722576274589521038941544404329146787184766663684470678820141423 : Int) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS004G038082F01AtanSeries.lo) = q11EdgeS004G038082F01AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt27 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt28 : (74472337847914296635056786772508937583578994284619069310250616521981741783486857242771389700792977783183114300610640558075501582205121602729597376011735556061941690003703441 : Int) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) = (74472337847914296635056786772508937583578994284619069310250616521981741783486857242771389700792977783183114300610640558075501582205121602729597376011735556061941690003703441 : Int) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS004G038082F01AtanSeries.hi) = q11EdgeS004G038082F01AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G038082F01AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_46acc924fb9d8990 : q11EdgeS004G038082F01AtanPositive.lo = N3.frac (293168503080030099078799858114243418875618351968268653830825293425202657489286184862127117405554440494383184524752106972245597075885864038653002179204374668437818940665280879) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G038082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_10e28639d6391ee0 : q11EdgeS004G038082F01AtanPositive.hi = N3.frac (293168503080243027989660562259556004463743098167435273025857589428438725344609690830965428818866232884878252293646681991913019608725043962439247937246497588831854900462044817) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G038082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G038082F01AtanPositive_exact : atanP q11EdgeS004G038082F01AtanMagnitude = q11EdgeS004G038082F01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G038082F01AtanMagnitude q11EdgeS004G038082F01AtanReduced q11EdgeS004G038082F01AtanShifted q11EdgeS004G038082F01AtanPositive
    q11EdgeS004G038082F01AtanReduced_exact q11EdgeS004G038082F01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G038082F01AtanMagnitude = N3.frac (892503798483310540981) (293977863770000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (293977863770000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 293977863769999999999 rfl
  have hInt7 : (1 : Int) * 293977863770000000000 < (892503798483310540981 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 598525934713310540980 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G038082F01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G038082F01AtanShifted.lo = N3.frac (74472337847701367725366319769519222713983963402068316812135770050206069590403627938027446119695856546058815589722576274589521038941544404329146787184766663684470678820141423) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ca1a055ab89d5845
  have hBridge24 : q11EdgeS004G038082F01AtanShifted.hi = N3.frac (74472337847914296635056786772508937583578994284619069310250616521981741783486857242771389700792977783183114300610640558075501582205121602729597376011735556061941690003703441) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a3382c9ee626740a
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt32 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt33 : ((157079632679489661923 : Int) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) - (74472337847914296635056786772508937583578994284619069310250616521981741783486857242771389700792977783183114300610640558075501582205121602729597376011735556061941690003703441 : Int) * 100000000000000000000) * (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) = (293168503080030099078799858114243418875618351968268653830825293425202657489286184862127117405554440494383184524752106972245597075885864038653002179204374668437818940665280879 : Int) * 100000000000000000000 * ((68187713623046875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G038082F01AtanShifted.hi) = N3.frac (293168503080030099078799858114243418875618351968268653830825293425202657489286184862127117405554440494383184524752106972245597075885864038653002179204374668437818940665280879) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt42 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt43 : ((314159265358979323847 : Int) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) - (74472337847701367725366319769519222713983963402068316812135770050206069590403627938027446119695856546058815589722576274589521038941544404329146787184766663684470678820141423 : Int) * 200000000000000000000) * (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) = (293168503080243027989660562259556004463743098167435273025857589428438725344609690830965428818866232884878252293646681991913019608725043962439247937246497588831854900462044817 : Int) * 200000000000000000000 * ((68187713623046875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G038082F01AtanShifted.lo) = N3.frac (293168503080243027989660562259556004463743098167435273025857589428438725344609690830965428818866232884878252293646681991913019608725043962439247937246497588831854900462044817) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G038082F01AtanPositive.lo = N3.frac (293168503080030099078799858114243418875618351968268653830825293425202657489286184862127117405554440494383184524752106972245597075885864038653002179204374668437818940665280879) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_46acc924fb9d8990
  have hBridge46 : q11EdgeS004G038082F01AtanPositive.hi = N3.frac (293168503080243027989660562259556004463743098167435273025857589428438725344609690830965428818866232884878252293646681991913019608725043962439247937246497588831854900462044817) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_10e28639d6391ee0
  have hInt47 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt48 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt49 : (293168503080030099078799858114243418875618351968268653830825293425202657489286184862127117405554440494383184524752106972245597075885864038653002179204374668437818940665280879 : Int) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) = (293168503080030099078799858114243418875618351968268653830825293425202657489286184862127117405554440494383184524752106972245597075885864038653002179204374668437818940665280879 : Int) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G038082F01AtanShifted.hi) = q11EdgeS004G038082F01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt52 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt53 : (293168503080243027989660562259556004463743098167435273025857589428438725344609690830965428818866232884878252293646681991913019608725043962439247937246497588831854900462044817 : Int) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) = (293168503080243027989660562259556004463743098167435273025857589428438725344609690830965428818866232884878252293646681991913019608725043962439247937246497588831854900462044817 : Int) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G038082F01AtanShifted.lo) = q11EdgeS004G038082F01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G038082F01AtanValue_exact : atanI q11EdgeS004G038082F01AtanArgument = q11EdgeS004G038082F01AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G038082F01AtanArgument q11EdgeS004G038082F01AtanMagnitude q11EdgeS004G038082F01AtanPositive q11EdgeS004G038082F01AtanValue
    q11EdgeS004G038082F01AtanMagnitude_exact q11EdgeS004G038082F01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G038082F01AtanArgument = N3.frac (892503798483310540981) (293977863770000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (293977863770000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 293977863769999999999 rfl
  have hInt7 : (0 : Int) * 293977863770000000000 ≤ (892503798483310540981 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 892503798483310540981 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G038082F01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G038082F01AtanPositive.lo = N3.frac (293168503080030099078799858114243418875618351968268653830825293425202657489286184862127117405554440494383184524752106972245597075885864038653002179204374668437818940665280879) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_46acc924fb9d8990
  have hBridge10 : q11EdgeS004G038082F01AtanPositive.hi = N3.frac (293168503080243027989660562259556004463743098167435273025857589428438725344609690830965428818866232884878252293646681991913019608725043962439247937246497588831854900462044817) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_10e28639d6391ee0
  have hInt11 : 0 < ((68187713623046875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt12 : (1377251526106 : Int) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) ≤ (293168503080030099078799858114243418875618351968268653830825293425202657489286184862127117405554440494383184524752106972245597075885864038653002179204374668437818940665280879 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 157560060807551623924545717942791230156644130206265602692038175331891241500862754341634913771279190151202739467590411777613096794152663406314724448381890490046939637538095104 rfl
  have hInt13 : (293168503080030099078799858114243418875618351968268653830825293425202657489286184862127117405554440494383184524752106972245597075885864038653002179204374668437818940665280879 : Int) * 1099511627776 < ((1377251526106 : Int)+1) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 76487367657022519781397345380382109226845776085813529756017157486982324942071476332518897830022957085085658447530133299545937048878142196998265274258493509953060362461904895 rfl
  have hBridge14 : (rdn q11EdgeS004G038082F01AtanPositive.lo) = N3.frac (1377251526106) 1099511627776 := root129_rdn_cert (1377251526106 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((68187713623046875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt16 : ((1377251526108 : Int)-1) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) < (293168503080243027989660562259556004463743098167435273025857589428438725344609690830965428818866232884878252293646681991913019608725043962439247937246497588831854900462044817 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 157630445724001100224794474957975879565712789686873061652730773713354989930592237469129068459379235991621101562744829940841595782276552307871349702866851968465351245134036991 rfl
  have hInt17 : (293168503080243027989660562259556004463743098167435273025857589428438725344609690830965428818866232884878252293646681991913019608725043962439247937246497588831854900462044817 : Int) * 1099511627776 ≤ (1377251526108 : Int) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 76416982740573043481148588365197459817777116605206070795324559105518576512341993205024743141922911244667296352375715136317438060754253295441640019773532031534648754865963008 rfl
  have hBridge18 : (rup q11EdgeS004G038082F01AtanPositive.hi) = N3.frac (1377251526108) 1099511627776 := root129_rup_cert (1377251526108 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G038082F01AtanValue.lo = N3.frac (688625763053) (549755813888) := rfl
  have hBridge20 : q11EdgeS004G038082F01AtanValue.hi = N3.frac (344312881527) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1377251526106 : Int) * 549755813888 = (688625763053 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G038082F01AtanPositive.lo) = q11EdgeS004G038082F01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1377251526108 : Int) * 274877906944 = (344312881527 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G038082F01AtanPositive.hi) = q11EdgeS004G038082F01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G038082F01 : EV := ⟨⟨((1068184372593 : Rat) / 549755813888), ((534092186731 : Rat) / 274877906944)⟩, ⟨((2643681335939 : Rat) / 2199023255552), ((2643681337037 : Rat) / 2199023255552)⟩, ⟨((688625763053 : Rat) / 549755813888), ((344312881527 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS004G038082F01AtU_exact : edge q11EdgeS004G038082F01U q11EdgeS004G038082Y = q11EdgeS004G038082F01 := by
  refine q11Edge082_exact q11EdgeS004G038082F01U q11EdgeS004G038082Y q11EdgeS004G038082F01LogArgument q11EdgeS004G038082F01AtanArgument q11EdgeS004G038082F01LogValue q11EdgeS004G038082F01AtanValue q11EdgeS004G038082F01
    q11EdgeS004G038082F01LogArgument_exact q11EdgeS004G038082F01AtanArgument_exact q11EdgeS004G038082F01LogValue_exact q11EdgeS004G038082F01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G038082F01U = N3.frac (892503798483310540981) (282400206314498845000) := rfl
  have hBridge5 : q11EdgeS004G038082Y = N3.frac (58795572754000000) (56480041262899769) := rfl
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
  have hInt17 : 0 < (282400206314498845000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 282400206314498844999 rfl
  have hInt18 : (0 : Int) * 282400206314498845000 ≤ (892503798483310540981 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 892503798483310540981 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G038082F01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (56480041262899769 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 56480041262899768 rfl
  have hInt22 : (0 : Int) * 56480041262899769 ≤ (58795572754000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 58795572754000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G038082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G038082F01LogValue.lo = N3.frac (2643681335939) (1099511627776) := rfl
  have hBridge25 : q11EdgeS004G038082F01LogValue.hi = N3.frac (2643681337037) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (2643681335939 : Int) * (2199023255552 : Int) = (2643681335939 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G038082F01LogValue.lo) = N3.frac (2643681335939) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (2643681337037 : Int) * (2199023255552 : Int) = (2643681337037 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G038082F01LogValue.hi) = N3.frac (2643681337037) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G038082F01AtanValue.lo = N3.frac (688625763053) (549755813888) := rfl
  have hBridge37 : q11EdgeS004G038082F01AtanValue.hi = N3.frac (344312881527) (274877906944) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((2643681335939 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (444658080387 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G038082F01LogValue.lo) - (1 : Rat)) = N3.frac (444658080387) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (282400206314498845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (621004621058265717711243837440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (892503798483310540981 : Int) * (444658080387 : Int) * (621004621058265717711243837440000 : Int) = (396859025771694747209413955839647 : Int) * 282400206314498845000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS004G038082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G038082F01LogValue.lo) - (1 : Rat))) = N3.frac (396859025771694747209413955839647) (621004621058265717711243837440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (56480041262899769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (242579930100885045980954624 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (58795572754000000 : Int) * (688625763053 : Int) * (242579930100885045980954624 : Int) = (316313641811417395765328125 : Int) * 56480041262899769 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS004G038082Y * q11EdgeS004G038082F01AtanValue.lo) = N3.frac (316313641811417395765328125) (242579930100885045980954624) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (621004621058265717711243837440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (242579930100885045980954624 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (621004621058265717711243837440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((396859025771694747209413955839647 : Int) * 242579930100885045980954624 + (316313641811417395765328125 : Int) * 621004621058265717711243837440000) * (621004621058265717711243837440000 : Int) = (1206621948808923280368653955839647 : Int) * 621004621058265717711243837440000 * 242579930100885045980954624 := rfl
  have hBridge57 : ((q11EdgeS004G038082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G038082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS004G038082Y * q11EdgeS004G038082F01AtanValue.lo)) = N3.frac (1206621948808923280368653955839647) (621004621058265717711243837440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((2643681337037 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (444658081485 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G038082F01LogValue.hi) - (1 : Rat)) = N3.frac (444658081485) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (282400206314498845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (124200924211653143542248767488000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (892503798483310540981 : Int) * (444658081485 : Int) * (124200924211653143542248767488000 : Int) = (79371805350332783588817785967357 : Int) * 282400206314498845000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS004G038082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G038082F01LogValue.hi) - (1 : Rat))) = N3.frac (79371805350332783588817785967357) (124200924211653143542248767488000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (56480041262899769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (121289965050442522990477312 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (58795572754000000 : Int) * (344312881527 : Int) * (121289965050442522990477312 : Int) = (158156820905938368088734375 : Int) * 56480041262899769 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS004G038082Y * q11EdgeS004G038082F01AtanValue.hi) = N3.frac (158156820905938368088734375) (121289965050442522990477312) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (124200924211653143542248767488000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (121289965050442522990477312 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (124200924211653143542248767488000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((79371805350332783588817785967357 : Int) * 121289965050442522990477312 + (158156820905938368088734375 : Int) * 124200924211653143542248767488000) * (124200924211653143542248767488000 : Int) = (241324389958013672511681785967357 : Int) * 124200924211653143542248767488000 * 121289965050442522990477312 := rfl
  have hBridge77 : ((q11EdgeS004G038082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G038082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS004G038082Y * q11EdgeS004G038082F01AtanValue.hi)) = N3.frac (241324389958013672511681785967357) (124200924211653143542248767488000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (621004621058265717711243837440000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (2136368745186 : Int) * 621004621058265717711243837440000 ≤ (1206621948808923280368653955839647 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 194017651908643476343727243395072 rfl
  have hInt80 : (1206621948808923280368653955839647 : Int) * 1099511627776 < ((2136368745186 : Int)+1) * 621004621058265717711243837440000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 426986969149622241367516594044927 rfl
  have hBridge81 : (rdn ((q11EdgeS004G038082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G038082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS004G038082Y * q11EdgeS004G038082F01AtanValue.lo))) = N3.frac (2136368745186) 1099511627776 := root129_rdn_cert (2136368745186 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (124200924211653143542248767488000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((2136368746924 : Int)-1) * 124200924211653143542248767488000 < (241324389958013672511681785967357 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 57883455315177956419787431084031 rfl
  have hInt84 : (241324389958013672511681785967357 : Int) * 1099511627776 ≤ (2136368746924 : Int) * 124200924211653143542248767488000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 66317468896475187122461336403968 rfl
  have hBridge85 : (rup ((q11EdgeS004G038082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G038082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS004G038082Y * q11EdgeS004G038082F01AtanValue.hi))) = N3.frac (2136368746924) 1099511627776 := root129_rup_cert (2136368746924 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G038082F01.g.lo = N3.frac (1068184372593) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (2136368745186 : Int) * 549755813888 = (1068184372593 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G038082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G038082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS004G038082Y * q11EdgeS004G038082F01AtanValue.lo))) = q11EdgeS004G038082F01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G038082F01.g.hi = N3.frac (534092186731) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2136368746924 : Int) * 274877906944 = (534092186731 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G038082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G038082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS004G038082Y * q11EdgeS004G038082F01AtanValue.hi))) = q11EdgeS004G038082F01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G038082F01.l.lo = N3.frac (2643681335939) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (2643681335939 : Int) * 2199023255552 = (2643681335939 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G038082F01LogValue.lo) = q11EdgeS004G038082F01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G038082F01.l.hi = N3.frac (2643681337037) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (2643681337037 : Int) * 2199023255552 = (2643681337037 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G038082F01LogValue.hi) = q11EdgeS004G038082F01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G038082F01.a.lo = N3.frac (688625763053) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (688625763053 : Int) * 549755813888 = (688625763053 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS004G038082F01AtanValue.lo = q11EdgeS004G038082F01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G038082F01.a.hi = N3.frac (344312881527) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (344312881527 : Int) * 274877906944 = (344312881527 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS004G038082F01AtanValue.hi = q11EdgeS004G038082F01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G038082F01_exact : edge (q11EdgeS004G038082X + frequencyEdge 1) q11EdgeS004G038082Y = q11EdgeS004G038082F01 := by
  rw [q11EdgeS004G038082F01U_exact]
  exact q11EdgeS004G038082F01AtU_exact

end Li2Lean.P0.Q11Data
end
