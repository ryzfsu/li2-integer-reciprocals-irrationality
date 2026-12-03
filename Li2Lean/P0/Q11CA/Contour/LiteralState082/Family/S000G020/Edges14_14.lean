/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S000G020.Coordinates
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
def q11EdgeS000G020082E0U : Rat := ((12031814305476703188449 : Rat) / 5001236315068554005000)
def q11EdgeS000G020082E0LogArgument : Rat := ((144796972280728861797369323855767442807025601 : Rat) / 25012364679160488783694082801601540025000000)
def q11EdgeS000G020082E0AtanArgument : Rat := ((12031814305476703188449 : Rat) / 180046658550000000000)
theorem q11EdgeS000G020082E0U_exact : q11EdgeS000G020082X = q11EdgeS000G020082E0U := by
  have hBridge1 : q11EdgeS000G020082X = N3.frac (12031814305476703188449) (5001236315068554005000) := rfl
  have hBridge2 : q11EdgeS000G020082E0U = N3.frac (12031814305476703188449) (5001236315068554005000) := rfl
  have hInt3 : (5001236315068554005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5001236315068554005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (12031814305476703188449 : Int) * 5001236315068554005000 = (12031814305476703188449 : Int) * 5001236315068554005000 := rfl
  have hBridge6 : q11EdgeS000G020082X = q11EdgeS000G020082E0U := by simpa only [hBridge1, hBridge2] using N3.eq hInt3 hInt4 hInt5
  exact hBridge6
theorem q11EdgeS000G020082E0LogArgument_exact : q11EdgeS000G020082E0U ^ 2 + q11EdgeS000G020082Y ^ 2 = q11EdgeS000G020082E0LogArgument := by
  have hBridge1 : q11EdgeS000G020082E0U = N3.frac (12031814305476703188449) (5001236315068554005000) := rfl
  have hInt2 : (5001236315068554005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5001236315068554005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25012364679160488783694082801601540025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (12031814305476703188449 : Int) * (12031814305476703188449 : Int) * (25012364679160488783694082801601540025000000 : Int) = (144764555481473841509266823855767442807025601 : Int) * 5001236315068554005000 * 5001236315068554005000 := rfl
  have hBridge6 : (q11EdgeS000G020082E0U * q11EdgeS000G020082E0U) = N3.frac (144764555481473841509266823855767442807025601) (25012364679160488783694082801601540025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G020082E0U ^ 2) = (q11EdgeS000G020082E0U * q11EdgeS000G020082E0U) := pow_two q11EdgeS000G020082E0U
  have hBridge8 : (q11EdgeS000G020082E0U ^ 2) = N3.frac (144764555481473841509266823855767442807025601) (25012364679160488783694082801601540025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G020082Y = N3.frac (36009331710000000) (1000247263013710801) := rfl
  have hInt10 : (1000247263013710801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1000247263013710801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1000494587166419551347763312064061601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (36009331710000000 : Int) * (36009331710000000 : Int) * (1000494587166419551347763312064061601 : Int) = (1296671970200811524100000000000000 : Int) * 1000247263013710801 * 1000247263013710801 := rfl
  have hBridge14 : (q11EdgeS000G020082Y * q11EdgeS000G020082Y) = N3.frac (1296671970200811524100000000000000) (1000494587166419551347763312064061601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS000G020082Y ^ 2) = (q11EdgeS000G020082Y * q11EdgeS000G020082Y) := pow_two q11EdgeS000G020082Y
  have hBridge16 : (q11EdgeS000G020082Y ^ 2) = N3.frac (1296671970200811524100000000000000) (1000494587166419551347763312064061601) := hBridge15.trans hBridge14
  have hInt17 : (25012364679160488783694082801601540025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1000494587166419551347763312064061601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25012364679160488783694082801601540025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((144764555481473841509266823855767442807025601 : Int) * 1000494587166419551347763312064061601 + (1296671970200811524100000000000000 : Int) * 25012364679160488783694082801601540025000000) * (25012364679160488783694082801601540025000000 : Int) = (144796972280728861797369323855767442807025601 : Int) * 25012364679160488783694082801601540025000000 * 1000494587166419551347763312064061601 := rfl
  have hBridge21 : ((q11EdgeS000G020082E0U ^ 2) + (q11EdgeS000G020082Y ^ 2)) = N3.frac (144796972280728861797369323855767442807025601) (25012364679160488783694082801601540025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G020082E0LogArgument = N3.frac (144796972280728861797369323855767442807025601) (25012364679160488783694082801601540025000000) := rfl
  have hInt23 : (25012364679160488783694082801601540025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25012364679160488783694082801601540025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (144796972280728861797369323855767442807025601 : Int) * 25012364679160488783694082801601540025000000 = (144796972280728861797369323855767442807025601 : Int) * 25012364679160488783694082801601540025000000 := rfl
  have hBridge26 : ((q11EdgeS000G020082E0U ^ 2) + (q11EdgeS000G020082Y ^ 2)) = q11EdgeS000G020082E0LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G020082E0AtanArgument_exact : q11EdgeS000G020082E0U / q11EdgeS000G020082Y = q11EdgeS000G020082E0AtanArgument := by
  have hBridge1 : q11EdgeS000G020082E0U = N3.frac (12031814305476703188449) (5001236315068554005000) := rfl
  have hBridge2 : q11EdgeS000G020082Y = N3.frac (36009331710000000) (1000247263013710801) := rfl
  have hInt3 : (5001236315068554005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1000247263013710801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (180046658550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (36009331710000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (12031814305476703188449 : Int) * 1000247263013710801 * (180046658550000000000 : Int) = (12031814305476703188449 : Int) * 5001236315068554005000 * (36009331710000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G020082E0U / q11EdgeS000G020082Y) = N3.frac (12031814305476703188449) (180046658550000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G020082E0AtanArgument = N3.frac (12031814305476703188449) (180046658550000000000) := rfl
  have hInt10 : (180046658550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (180046658550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12031814305476703188449 : Int) * 180046658550000000000 = (12031814305476703188449 : Int) * 180046658550000000000 := rfl
  have hBridge13 : (q11EdgeS000G020082E0U / q11EdgeS000G020082Y) = q11EdgeS000G020082E0AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G020082E0LogK : Int := 3
def q11EdgeS000G020082E0LogDown : Rat := ((397818130981 : Rat) / 549755813888)
def q11EdgeS000G020082E0LogUp : Rat := ((795636261963 : Rat) / 1099511627776)
def q11EdgeS000G020082E0LogY : Rat := ((-151937682907 : Rat) / 947573944869)
theorem q11EdgeS000G020082E0LogK_exact : logRed q11EdgeS000G020082E0LogArgument = q11EdgeS000G020082E0LogK := by
  have hBridge1 : q11EdgeS000G020082E0LogArgument = N3.frac (144796972280728861797369323855767442807025601) (25012364679160488783694082801601540025000000) := rfl
  have hInt2 : (25012364679160488783694082801601540025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-10270019726044763030447595318407006892665599 : Int) * 144796972280728861797369323855767442807025601 + (59453305621823913392238988842458853825440621 : Int) * 25012364679160488783694082801601540025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G020082E0LogArgument.num = (144796972280728861797369323855767442807025601 : Int) ∧ q11EdgeS000G020082E0LogArgument.den = (25012364679160488783694082801601540025000000 : Nat) := N3.canonical hInt2 (-10270019726044763030447595318407006892665599) (59453305621823913392238988842458853825440621) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 146 ≤ 144796972280728861797369323855767442807025601 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (144796972280728861797369323855767442807025601 : Nat) < 2 ^ (146 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 144796972280728861797369323855767442807025601 = 146 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25012364679160488783694082801601540025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25012364679160488783694082801601540025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25012364679160488783694082801601540025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (25012364679160488783694082801601540025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (100049458716641955134776331206406160100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (144796972280728861797369323855767442807025601 : Int) * 1 * (100049458716641955134776331206406160100000000 : Int) = (144796972280728861797369323855767442807025601 : Int) * 25012364679160488783694082801601540025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS000G020082E0LogArgument / pow2z (2 : Int)) = N3.frac (144796972280728861797369323855767442807025601) (100049458716641955134776331206406160100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (100049458716641955134776331206406160100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 100049458716641955134776331206406160099999999 rfl
  have hInt41 : (4 : Int) * 100049458716641955134776331206406160100000000 < (144796972280728861797369323855767442807025601 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34193081975618764853002646741677688021076802 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS000G020082E0LogArgument / pow2z (2 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (146 : Int) - 144 = 2 := rfl
  have he : (Nat.log2 q11EdgeS000G020082E0LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G020082E0LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 144796972280728861797369323855767442807025601 : Int) - (Nat.log2 25012364679160488783694082801601540025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS000G020082E0LogArgument (2) he hBridge42
theorem q11EdgeS000G020082E0LogDown_exact : rdn (q11EdgeS000G020082E0LogArgument / pow2z q11EdgeS000G020082E0LogK) = q11EdgeS000G020082E0LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G020082E0LogK = pow2z (3 : Int) := by simp only [q11EdgeS000G020082E0LogK]
  have hBridge8 : pow2z q11EdgeS000G020082E0LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G020082E0LogArgument = N3.frac (144796972280728861797369323855767442807025601) (25012364679160488783694082801601540025000000) := rfl
  have hInt10 : (25012364679160488783694082801601540025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (200098917433283910269552662412812320200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (144796972280728861797369323855767442807025601 : Int) * 1 * (200098917433283910269552662412812320200000000 : Int) = (144796972280728861797369323855767442807025601 : Int) * 25012364679160488783694082801601540025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS000G020082E0LogArgument / pow2z q11EdgeS000G020082E0LogK) = N3.frac (144796972280728861797369323855767442807025601) (200098917433283910269552662412812320200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (200098917433283910269552662412812320200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (795636261962 : Int) * 200098917433283910269552662412812320200000000 ≤ (144796972280728861797369323855767442807025601 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 159656181383782203268475506669476972014693376 rfl
  have hInt18 : (144796972280728861797369323855767442807025601 : Int) * 1099511627776 < ((795636261962 : Int)+1) * 200098917433283910269552662412812320200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40442736049501707001077155743335348185306623 rfl
  have hBridge19 : (rdn (q11EdgeS000G020082E0LogArgument / pow2z q11EdgeS000G020082E0LogK)) = N3.frac (795636261962) 1099511627776 := root129_rdn_cert (795636261962 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G020082E0LogDown = N3.frac (397818130981) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (795636261962 : Int) * 549755813888 = (397818130981 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G020082E0LogArgument / pow2z q11EdgeS000G020082E0LogK)) = q11EdgeS000G020082E0LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G020082E0LogUp_exact : rup (q11EdgeS000G020082E0LogArgument / pow2z q11EdgeS000G020082E0LogK) = q11EdgeS000G020082E0LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G020082E0LogK = pow2z (3 : Int) := by simp only [q11EdgeS000G020082E0LogK]
  have hBridge8 : pow2z q11EdgeS000G020082E0LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G020082E0LogArgument = N3.frac (144796972280728861797369323855767442807025601) (25012364679160488783694082801601540025000000) := rfl
  have hInt10 : (25012364679160488783694082801601540025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (200098917433283910269552662412812320200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (144796972280728861797369323855767442807025601 : Int) * 1 * (200098917433283910269552662412812320200000000 : Int) = (144796972280728861797369323855767442807025601 : Int) * 25012364679160488783694082801601540025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS000G020082E0LogArgument / pow2z q11EdgeS000G020082E0LogK) = N3.frac (144796972280728861797369323855767442807025601) (200098917433283910269552662412812320200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (200098917433283910269552662412812320200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((795636261963 : Int)-1) * 200098917433283910269552662412812320200000000 < (144796972280728861797369323855767442807025601 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 159656181383782203268475506669476972014693375 rfl
  have hInt18 : (144796972280728861797369323855767442807025601 : Int) * 1099511627776 ≤ (795636261963 : Int) * 200098917433283910269552662412812320200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 40442736049501707001077155743335348185306624 rfl
  have hBridge19 : (rup (q11EdgeS000G020082E0LogArgument / pow2z q11EdgeS000G020082E0LogK)) = N3.frac (795636261963) 1099511627776 := root129_rup_cert (795636261963 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G020082E0LogUp = N3.frac (795636261963) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (795636261963 : Int) * 1099511627776 = (795636261963 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G020082E0LogArgument / pow2z q11EdgeS000G020082E0LogK)) = q11EdgeS000G020082E0LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G020082E0LogY_exact : logCoordinate q11EdgeS000G020082E0LogDown = q11EdgeS000G020082E0LogY := by
  have hBridge1 : q11EdgeS000G020082E0LogDown = N3.frac (397818130981) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((397818130981 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-151937682907 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS000G020082E0LogDown - (1 : Rat)) = N3.frac (-151937682907) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((397818130981 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (947573944869 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS000G020082E0LogDown + (1 : Rat)) = N3.frac (947573944869) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (947573944869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (947573944869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-151937682907 : Int) * 549755813888 * (947573944869 : Int) = (-151937682907 : Int) * 549755813888 * (947573944869 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G020082E0LogDown - (1 : Rat)) / (q11EdgeS000G020082E0LogDown + (1 : Rat))) = N3.frac (-151937682907) (947573944869) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G020082E0LogDown = ((q11EdgeS000G020082E0LogDown - (1 : Rat)) / (q11EdgeS000G020082E0LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G020082E0LogDown = N3.frac (-151937682907) (947573944869) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G020082E0LogY = N3.frac (-151937682907) (947573944869) := rfl
  have hInt23 : (947573944869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (947573944869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-151937682907 : Int) * 947573944869 = (-151937682907 : Int) * 947573944869 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G020082E0LogDown = q11EdgeS000G020082E0LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G020082E0LogH0 : Rat := ((75550029642561166068173279793229103058820074396792446797638865655756187675927969652472438796067993006160398120565954291684 : Rat) / 74898062000358357198036373622272426890634070843474455683915107200857181663812867598204744827853821134122134106349361147795)
def q11EdgeS000G020082E0LogH1 : Rat := ((28241973669843582478649122592439295603507384613035348920727926309979326195331526925811143302520761 : Rat) / 83415039402869484226229854535586058384658344191576483657758379678854646028917608745411753110267595)
def q11EdgeS000G020082E0LogH2 : Rat := ((18928282848784478147205352486164515788976631419263483088152618192365372704 : Rat) / 92900518554792206373244959607766127088766049902754064513007738473051699395)
def q11EdgeS000G020082E0LogH3 : Rat := ((3016488980848199661887450417779436275397546088685 : Rat) / 20692926382415401430415737293427240954153605344639)
def q11EdgeS000G020082E0LogH4 : Rat := ((373504656530552514275356 : Rat) / 3292286730313528388566257)
def q11EdgeS000G020082E0LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G020082E0LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G020082E0LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G020082E0LogP1 : Rat := ((23085059487148079970649 : Rat) / 897896380994598651427161)
def q11EdgeS000G020082E0LogP2 : Rat := ((532919971525165573031552685671833408701481201 : Rat) / 806217911003197458327885868575087309902088519921)
def q11EdgeS000G020082E0LogP3 : Rat := ((12302489244547708144699549110528264387872859164103736844446905269449 : Rat) / 723900144582796413298012672268307483808566622618862840361099260828974281)
def q11EdgeS000G020082E0LogP4 : Rat := ((284003696050383285176145757763970248866119154643548985029614665784600846323601891356402401 : Rat) / 649987320022359617347245619757813441958376707986310262268247114380685553472085262951260413846241)
def q11EdgeS000G020082E0LogP5 : Rat := ((6556242217893020346417158365458029160977189562098284750157280442085513146036058551948040073022645241338313128249 : Rat) / 583621262340454731413270443809915014732213539040060693640896939227458558419321046219777232424834969876276369659865151801)
def q11EdgeS000G020082E0LogP6 : Rat := ((151351241612212038654334781299617701806006129864713272324559774780342263703160614449748708019855700510178699181910942077773283292763601 : Rat) / 524031419326993551357881436090733190272437996216650991581657650088666776346725331278152491579732623863858182513529795824467679543462478559466961)
theorem q11EdgeS000G020082E0LogH6_exact : hsum (q11EdgeS000G020082E0LogY ^ 2) 6 0 = q11EdgeS000G020082E0LogH6 := by
  have hBridge1 : q11EdgeS000G020082E0LogY = N3.frac (-151937682907) (947573944869) := rfl
  have hInt2 : (947573944869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (947573944869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (897896380994598651427161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-151937682907 : Int) * (-151937682907 : Int) * (897896380994598651427161 : Int) = (23085059487148079970649 : Int) * 947573944869 * 947573944869 := rfl
  have hBridge6 : (q11EdgeS000G020082E0LogY * q11EdgeS000G020082E0LogY) = N3.frac (23085059487148079970649) (897896380994598651427161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G020082E0LogY ^ 2) = (q11EdgeS000G020082E0LogY * q11EdgeS000G020082E0LogY) := pow_two q11EdgeS000G020082E0LogY
  have hBridge8 : (q11EdgeS000G020082E0LogY ^ 2) = N3.frac (23085059487148079970649) (897896380994598651427161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G020082E0LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G020082E0LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G020082E0LogH5_exact : hsum (q11EdgeS000G020082E0LogY ^ 2) 5 1 = q11EdgeS000G020082E0LogH5 := by
  have hBridge1 : q11EdgeS000G020082E0LogY = N3.frac (-151937682907) (947573944869) := rfl
  have hInt2 : (947573944869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (947573944869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (897896380994598651427161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-151937682907 : Int) * (-151937682907 : Int) * (897896380994598651427161 : Int) = (23085059487148079970649 : Int) * 947573944869 * 947573944869 := rfl
  have hBridge6 : (q11EdgeS000G020082E0LogY * q11EdgeS000G020082E0LogY) = N3.frac (23085059487148079970649) (897896380994598651427161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G020082E0LogY ^ 2) = (q11EdgeS000G020082E0LogY * q11EdgeS000G020082E0LogY) := pow_two q11EdgeS000G020082E0LogY
  have hBridge8 : (q11EdgeS000G020082E0LogY ^ 2) = N3.frac (23085059487148079970649) (897896380994598651427161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G020082E0LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G020082E0LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (897896380994598651427161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (23085059487148079970649 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 897896380994598651427161 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G020082E0LogY ^ 2) * q11EdgeS000G020082E0LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G020082E0LogY ^ 2) * q11EdgeS000G020082E0LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G020082E0LogY ^ 2) * q11EdgeS000G020082E0LogH6)) = q11EdgeS000G020082E0LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G020082E0LogY ^ 2) 5 0 q11EdgeS000G020082E0LogH6 q11EdgeS000G020082E0LogH5 q11EdgeS000G020082E0LogH6_exact hBridge32
theorem q11EdgeS000G020082E0LogH4_exact : hsum (q11EdgeS000G020082E0LogY ^ 2) 4 2 = q11EdgeS000G020082E0LogH4 := by
  have hBridge1 : q11EdgeS000G020082E0LogY = N3.frac (-151937682907) (947573944869) := rfl
  have hInt2 : (947573944869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (947573944869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (897896380994598651427161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-151937682907 : Int) * (-151937682907 : Int) * (897896380994598651427161 : Int) = (23085059487148079970649 : Int) * 947573944869 * 947573944869 := rfl
  have hBridge6 : (q11EdgeS000G020082E0LogY * q11EdgeS000G020082E0LogY) = N3.frac (23085059487148079970649) (897896380994598651427161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G020082E0LogY ^ 2) = (q11EdgeS000G020082E0LogY * q11EdgeS000G020082E0LogY) := pow_two q11EdgeS000G020082E0LogY
  have hBridge8 : (q11EdgeS000G020082E0LogY ^ 2) = N3.frac (23085059487148079970649) (897896380994598651427161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G020082E0LogH4 = N3.frac (373504656530552514275356) (3292286730313528388566257) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G020082E0LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (897896380994598651427161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9876860190940585165698771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (23085059487148079970649 : Int) * (1 : Int) * (9876860190940585165698771 : Int) = (23085059487148079970649 : Int) * 897896380994598651427161 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G020082E0LogY ^ 2) * q11EdgeS000G020082E0LogH5) = N3.frac (23085059487148079970649) (9876860190940585165698771) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9876860190940585165698771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3292286730313528388566257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 9876860190940585165698771 + (23085059487148079970649 : Int) * 9) * (3292286730313528388566257 : Int) = (373504656530552514275356 : Int) * 9 * 9876860190940585165698771 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G020082E0LogY ^ 2) * q11EdgeS000G020082E0LogH5)) = N3.frac (373504656530552514275356) (3292286730313528388566257) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3292286730313528388566257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3292286730313528388566257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (373504656530552514275356 : Int) * 3292286730313528388566257 = (373504656530552514275356 : Int) * 3292286730313528388566257 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G020082E0LogY ^ 2) * q11EdgeS000G020082E0LogH5)) = q11EdgeS000G020082E0LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G020082E0LogY ^ 2) 4 1 q11EdgeS000G020082E0LogH5 q11EdgeS000G020082E0LogH4 q11EdgeS000G020082E0LogH5_exact hBridge32
theorem q11EdgeS000G020082E0LogH3_exact : hsum (q11EdgeS000G020082E0LogY ^ 2) 3 3 = q11EdgeS000G020082E0LogH3 := by
  have hBridge1 : q11EdgeS000G020082E0LogY = N3.frac (-151937682907) (947573944869) := rfl
  have hInt2 : (947573944869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (947573944869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (897896380994598651427161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-151937682907 : Int) * (-151937682907 : Int) * (897896380994598651427161 : Int) = (23085059487148079970649 : Int) * 947573944869 * 947573944869 := rfl
  have hBridge6 : (q11EdgeS000G020082E0LogY * q11EdgeS000G020082E0LogY) = N3.frac (23085059487148079970649) (897896380994598651427161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G020082E0LogY ^ 2) = (q11EdgeS000G020082E0LogY * q11EdgeS000G020082E0LogY) := pow_two q11EdgeS000G020082E0LogY
  have hBridge8 : (q11EdgeS000G020082E0LogY ^ 2) = N3.frac (23085059487148079970649) (897896380994598651427161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G020082E0LogH3 = N3.frac (3016488980848199661887450417779436275397546088685) (20692926382415401430415737293427240954153605344639) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G020082E0LogH4 = N3.frac (373504656530552514275356) (3292286730313528388566257) := rfl
  have hInt19 : (897896380994598651427161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3292286730313528388566257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2956132340345057347202248184775320136307657906377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (23085059487148079970649 : Int) * (373504656530552514275356 : Int) * (2956132340345057347202248184775320136307657906377 : Int) = (8622377214734616383600319000588019869984026044 : Int) * 897896380994598651427161 * 3292286730313528388566257 := rfl
  have hBridge23 : ((q11EdgeS000G020082E0LogY ^ 2) * q11EdgeS000G020082E0LogH4) = N3.frac (8622377214734616383600319000588019869984026044) (2956132340345057347202248184775320136307657906377) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2956132340345057347202248184775320136307657906377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (20692926382415401430415737293427240954153605344639 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2956132340345057347202248184775320136307657906377 + (8622377214734616383600319000588019869984026044 : Int) * 7) * (20692926382415401430415737293427240954153605344639 : Int) = (3016488980848199661887450417779436275397546088685 : Int) * 7 * 2956132340345057347202248184775320136307657906377 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G020082E0LogY ^ 2) * q11EdgeS000G020082E0LogH4)) = N3.frac (3016488980848199661887450417779436275397546088685) (20692926382415401430415737293427240954153605344639) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (20692926382415401430415737293427240954153605344639 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (20692926382415401430415737293427240954153605344639 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3016488980848199661887450417779436275397546088685 : Int) * 20692926382415401430415737293427240954153605344639 = (3016488980848199661887450417779436275397546088685 : Int) * 20692926382415401430415737293427240954153605344639 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G020082E0LogY ^ 2) * q11EdgeS000G020082E0LogH4)) = q11EdgeS000G020082E0LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G020082E0LogY ^ 2) 3 2 q11EdgeS000G020082E0LogH4 q11EdgeS000G020082E0LogH3 q11EdgeS000G020082E0LogH4_exact hBridge32
theorem q11EdgeS000G020082E0LogH2_exact : hsum (q11EdgeS000G020082E0LogY ^ 2) 2 4 = q11EdgeS000G020082E0LogH2 := by
  have hBridge1 : q11EdgeS000G020082E0LogY = N3.frac (-151937682907) (947573944869) := rfl
  have hInt2 : (947573944869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (947573944869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (897896380994598651427161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-151937682907 : Int) * (-151937682907 : Int) * (897896380994598651427161 : Int) = (23085059487148079970649 : Int) * 947573944869 * 947573944869 := rfl
  have hBridge6 : (q11EdgeS000G020082E0LogY * q11EdgeS000G020082E0LogY) = N3.frac (23085059487148079970649) (897896380994598651427161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G020082E0LogY ^ 2) = (q11EdgeS000G020082E0LogY * q11EdgeS000G020082E0LogY) := pow_two q11EdgeS000G020082E0LogY
  have hBridge8 : (q11EdgeS000G020082E0LogY ^ 2) = N3.frac (23085059487148079970649) (897896380994598651427161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G020082E0LogH2 = N3.frac (18928282848784478147205352486164515788976631419263483088152618192365372704) (92900518554792206373244959607766127088766049902754064513007738473051699395) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G020082E0LogH3 = N3.frac (3016488980848199661887450417779436275397546088685) (20692926382415401430415737293427240954153605344639) := rfl
  have hInt19 : (897896380994598651427161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (20692926382415401430415737293427240954153605344639 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (18580103710958441274648991921553225417753209980550812902601547694610339879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (23085059487148079970649 : Int) * (3016488980848199661887450417779436275397546088685 : Int) * (18580103710958441274648991921553225417753209980550812902601547694610339879 : Int) = (69635827565207374511272112922258074244684287742534037110214099551006565 : Int) * 897896380994598651427161 * 20692926382415401430415737293427240954153605344639 := rfl
  have hBridge23 : ((q11EdgeS000G020082E0LogY ^ 2) * q11EdgeS000G020082E0LogH3) = N3.frac (69635827565207374511272112922258074244684287742534037110214099551006565) (18580103710958441274648991921553225417753209980550812902601547694610339879) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (18580103710958441274648991921553225417753209980550812902601547694610339879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (92900518554792206373244959607766127088766049902754064513007738473051699395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 18580103710958441274648991921553225417753209980550812902601547694610339879 + (69635827565207374511272112922258074244684287742534037110214099551006565 : Int) * 5) * (92900518554792206373244959607766127088766049902754064513007738473051699395 : Int) = (18928282848784478147205352486164515788976631419263483088152618192365372704 : Int) * 5 * 18580103710958441274648991921553225417753209980550812902601547694610339879 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G020082E0LogY ^ 2) * q11EdgeS000G020082E0LogH3)) = N3.frac (18928282848784478147205352486164515788976631419263483088152618192365372704) (92900518554792206373244959607766127088766049902754064513007738473051699395) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (92900518554792206373244959607766127088766049902754064513007738473051699395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (92900518554792206373244959607766127088766049902754064513007738473051699395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (18928282848784478147205352486164515788976631419263483088152618192365372704 : Int) * 92900518554792206373244959607766127088766049902754064513007738473051699395 = (18928282848784478147205352486164515788976631419263483088152618192365372704 : Int) * 92900518554792206373244959607766127088766049902754064513007738473051699395 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G020082E0LogY ^ 2) * q11EdgeS000G020082E0LogH3)) = q11EdgeS000G020082E0LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G020082E0LogY ^ 2) 2 3 q11EdgeS000G020082E0LogH3 q11EdgeS000G020082E0LogH2 q11EdgeS000G020082E0LogH3_exact hBridge32
theorem q11EdgeS000G020082E0LogH1_exact : hsum (q11EdgeS000G020082E0LogY ^ 2) 1 5 = q11EdgeS000G020082E0LogH1 := by
  have hBridge1 : q11EdgeS000G020082E0LogY = N3.frac (-151937682907) (947573944869) := rfl
  have hInt2 : (947573944869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (947573944869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (897896380994598651427161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-151937682907 : Int) * (-151937682907 : Int) * (897896380994598651427161 : Int) = (23085059487148079970649 : Int) * 947573944869 * 947573944869 := rfl
  have hBridge6 : (q11EdgeS000G020082E0LogY * q11EdgeS000G020082E0LogY) = N3.frac (23085059487148079970649) (897896380994598651427161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G020082E0LogY ^ 2) = (q11EdgeS000G020082E0LogY * q11EdgeS000G020082E0LogY) := pow_two q11EdgeS000G020082E0LogY
  have hBridge8 : (q11EdgeS000G020082E0LogY ^ 2) = N3.frac (23085059487148079970649) (897896380994598651427161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G020082E0LogH1 = N3.frac (28241973669843582478649122592439295603507384613035348920727926309979326195331526925811143302520761) (83415039402869484226229854535586058384658344191576483657758379678854646028917608745411753110267595) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G020082E0LogH2 = N3.frac (18928282848784478147205352486164515788976631419263483088152618192365372704) (92900518554792206373244959607766127088766049902754064513007738473051699395) := rfl
  have hInt19 : (897896380994598651427161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (92900518554792206373244959607766127088766049902754064513007738473051699395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (83415039402869484226229854535586058384658344191576483657758379678854646028917608745411753110267595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (23085059487148079970649 : Int) * (18928282848784478147205352486164515788976631419263483088152618192365372704 : Int) * (83415039402869484226229854535586058384658344191576483657758379678854646028917608745411753110267595 : Int) = (436960535553754403239171080577276141954603215843187701475133083694444185692324010673892265764896 : Int) * 897896380994598651427161 * 92900518554792206373244959607766127088766049902754064513007738473051699395 := rfl
  have hBridge23 : ((q11EdgeS000G020082E0LogY ^ 2) * q11EdgeS000G020082E0LogH2) = N3.frac (436960535553754403239171080577276141954603215843187701475133083694444185692324010673892265764896) (83415039402869484226229854535586058384658344191576483657758379678854646028917608745411753110267595) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (83415039402869484226229854535586058384658344191576483657758379678854646028917608745411753110267595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (83415039402869484226229854535586058384658344191576483657758379678854646028917608745411753110267595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 83415039402869484226229854535586058384658344191576483657758379678854646028917608745411753110267595 + (436960535553754403239171080577276141954603215843187701475133083694444185692324010673892265764896 : Int) * 3) * (83415039402869484226229854535586058384658344191576483657758379678854646028917608745411753110267595 : Int) = (28241973669843582478649122592439295603507384613035348920727926309979326195331526925811143302520761 : Int) * 3 * 83415039402869484226229854535586058384658344191576483657758379678854646028917608745411753110267595 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G020082E0LogY ^ 2) * q11EdgeS000G020082E0LogH2)) = N3.frac (28241973669843582478649122592439295603507384613035348920727926309979326195331526925811143302520761) (83415039402869484226229854535586058384658344191576483657758379678854646028917608745411753110267595) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (83415039402869484226229854535586058384658344191576483657758379678854646028917608745411753110267595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (83415039402869484226229854535586058384658344191576483657758379678854646028917608745411753110267595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (28241973669843582478649122592439295603507384613035348920727926309979326195331526925811143302520761 : Int) * 83415039402869484226229854535586058384658344191576483657758379678854646028917608745411753110267595 = (28241973669843582478649122592439295603507384613035348920727926309979326195331526925811143302520761 : Int) * 83415039402869484226229854535586058384658344191576483657758379678854646028917608745411753110267595 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G020082E0LogY ^ 2) * q11EdgeS000G020082E0LogH2)) = q11EdgeS000G020082E0LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G020082E0LogY ^ 2) 1 4 q11EdgeS000G020082E0LogH2 q11EdgeS000G020082E0LogH1 q11EdgeS000G020082E0LogH2_exact hBridge32
theorem q11EdgeS000G020082E0LogH0_exact : hsum (q11EdgeS000G020082E0LogY ^ 2) 0 6 = q11EdgeS000G020082E0LogH0 := by
  have hBridge1 : q11EdgeS000G020082E0LogY = N3.frac (-151937682907) (947573944869) := rfl
  have hInt2 : (947573944869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (947573944869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (897896380994598651427161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-151937682907 : Int) * (-151937682907 : Int) * (897896380994598651427161 : Int) = (23085059487148079970649 : Int) * 947573944869 * 947573944869 := rfl
  have hBridge6 : (q11EdgeS000G020082E0LogY * q11EdgeS000G020082E0LogY) = N3.frac (23085059487148079970649) (897896380994598651427161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G020082E0LogY ^ 2) = (q11EdgeS000G020082E0LogY * q11EdgeS000G020082E0LogY) := pow_two q11EdgeS000G020082E0LogY
  have hBridge8 : (q11EdgeS000G020082E0LogY ^ 2) = N3.frac (23085059487148079970649) (897896380994598651427161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G020082E0LogH0 = N3.frac (75550029642561166068173279793229103058820074396792446797638865655756187675927969652472438796067993006160398120565954291684) (74898062000358357198036373622272426890634070843474455683915107200857181663812867598204744827853821134122134106349361147795) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G020082E0LogH1 = N3.frac (28241973669843582478649122592439295603507384613035348920727926309979326195331526925811143302520761) (83415039402869484226229854535586058384658344191576483657758379678854646028917608745411753110267595) := rfl
  have hInt19 : (897896380994598651427161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (83415039402869484226229854535586058384658344191576483657758379678854646028917608745411753110267595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (74898062000358357198036373622272426890634070843474455683915107200857181663812867598204744827853821134122134106349361147795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (23085059487148079970649 : Int) * (28241973669843582478649122592439295603507384613035348920727926309979326195331526925811143302520761 : Int) * (74898062000358357198036373622272426890634070843474455683915107200857181663812867598204744827853821134122134106349361147795 : Int) = (651967642202808870136906170956676168186003553317991113723758454899006012115102054267693968214171872038264014216593143889 : Int) * 897896380994598651427161 * 83415039402869484226229854535586058384658344191576483657758379678854646028917608745411753110267595 := rfl
  have hBridge23 : ((q11EdgeS000G020082E0LogY ^ 2) * q11EdgeS000G020082E0LogH1) = N3.frac (651967642202808870136906170956676168186003553317991113723758454899006012115102054267693968214171872038264014216593143889) (74898062000358357198036373622272426890634070843474455683915107200857181663812867598204744827853821134122134106349361147795) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (74898062000358357198036373622272426890634070843474455683915107200857181663812867598204744827853821134122134106349361147795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (74898062000358357198036373622272426890634070843474455683915107200857181663812867598204744827853821134122134106349361147795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 74898062000358357198036373622272426890634070843474455683915107200857181663812867598204744827853821134122134106349361147795 + (651967642202808870136906170956676168186003553317991113723758454899006012115102054267693968214171872038264014216593143889 : Int) * 1) * (74898062000358357198036373622272426890634070843474455683915107200857181663812867598204744827853821134122134106349361147795 : Int) = (75550029642561166068173279793229103058820074396792446797638865655756187675927969652472438796067993006160398120565954291684 : Int) * 1 * 74898062000358357198036373622272426890634070843474455683915107200857181663812867598204744827853821134122134106349361147795 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G020082E0LogY ^ 2) * q11EdgeS000G020082E0LogH1)) = N3.frac (75550029642561166068173279793229103058820074396792446797638865655756187675927969652472438796067993006160398120565954291684) (74898062000358357198036373622272426890634070843474455683915107200857181663812867598204744827853821134122134106349361147795) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (74898062000358357198036373622272426890634070843474455683915107200857181663812867598204744827853821134122134106349361147795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (74898062000358357198036373622272426890634070843474455683915107200857181663812867598204744827853821134122134106349361147795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (75550029642561166068173279793229103058820074396792446797638865655756187675927969652472438796067993006160398120565954291684 : Int) * 74898062000358357198036373622272426890634070843474455683915107200857181663812867598204744827853821134122134106349361147795 = (75550029642561166068173279793229103058820074396792446797638865655756187675927969652472438796067993006160398120565954291684 : Int) * 74898062000358357198036373622272426890634070843474455683915107200857181663812867598204744827853821134122134106349361147795 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G020082E0LogY ^ 2) * q11EdgeS000G020082E0LogH1)) = q11EdgeS000G020082E0LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G020082E0LogY ^ 2) 0 5 q11EdgeS000G020082E0LogH1 q11EdgeS000G020082E0LogH0 q11EdgeS000G020082E0LogH1_exact hBridge32
theorem q11EdgeS000G020082E0LogP0_exact : (q11EdgeS000G020082E0LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G020082E0LogP0 := by
  have hBridge1 : q11EdgeS000G020082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G020082E0LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G020082E0LogP1_exact : (q11EdgeS000G020082E0LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G020082E0LogP1 := by
  have hBridge1 : q11EdgeS000G020082E0LogP1 = N3.frac (23085059487148079970649) (897896380994598651427161) := rfl
  have hBridge2 : q11EdgeS000G020082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G020082E0LogY = N3.frac (-151937682907) (947573944869) := rfl
  have hInt4 : (947573944869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (947573944869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (897896380994598651427161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-151937682907 : Int) * (-151937682907 : Int) * (897896380994598651427161 : Int) = (23085059487148079970649 : Int) * 947573944869 * 947573944869 := rfl
  have hBridge8 : (q11EdgeS000G020082E0LogY * q11EdgeS000G020082E0LogY) = N3.frac (23085059487148079970649) (897896380994598651427161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G020082E0LogY ^ 2) = (q11EdgeS000G020082E0LogY * q11EdgeS000G020082E0LogY) := pow_two q11EdgeS000G020082E0LogY
  have hBridge10 : (q11EdgeS000G020082E0LogY ^ 2) = N3.frac (23085059487148079970649) (897896380994598651427161) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (897896380994598651427161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (897896380994598651427161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (23085059487148079970649 : Int) * (897896380994598651427161 : Int) = (23085059487148079970649 : Int) * 1 * 897896380994598651427161 := rfl
  have hBridge15 : (q11EdgeS000G020082E0LogP0 * (q11EdgeS000G020082E0LogY ^ 2)) = N3.frac (23085059487148079970649) (897896380994598651427161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (897896380994598651427161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (897896380994598651427161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (23085059487148079970649 : Int) * 897896380994598651427161 = (23085059487148079970649 : Int) * 897896380994598651427161 := rfl
  have hBridge19 : (q11EdgeS000G020082E0LogP0 * (q11EdgeS000G020082E0LogY ^ 2)) = q11EdgeS000G020082E0LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G020082E0LogY ^ 2) 0 q11EdgeS000G020082E0LogP0 q11EdgeS000G020082E0LogP1 q11EdgeS000G020082E0LogP0_exact hBridge19
theorem q11EdgeS000G020082E0LogP2_exact : (q11EdgeS000G020082E0LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G020082E0LogP2 := by
  have hBridge1 : q11EdgeS000G020082E0LogP2 = N3.frac (532919971525165573031552685671833408701481201) (806217911003197458327885868575087309902088519921) := rfl
  have hBridge2 : q11EdgeS000G020082E0LogP1 = N3.frac (23085059487148079970649) (897896380994598651427161) := rfl
  have hBridge3 : q11EdgeS000G020082E0LogY = N3.frac (-151937682907) (947573944869) := rfl
  have hInt4 : (947573944869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (947573944869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (897896380994598651427161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-151937682907 : Int) * (-151937682907 : Int) * (897896380994598651427161 : Int) = (23085059487148079970649 : Int) * 947573944869 * 947573944869 := rfl
  have hBridge8 : (q11EdgeS000G020082E0LogY * q11EdgeS000G020082E0LogY) = N3.frac (23085059487148079970649) (897896380994598651427161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G020082E0LogY ^ 2) = (q11EdgeS000G020082E0LogY * q11EdgeS000G020082E0LogY) := pow_two q11EdgeS000G020082E0LogY
  have hBridge10 : (q11EdgeS000G020082E0LogY ^ 2) = N3.frac (23085059487148079970649) (897896380994598651427161) := hBridge9.trans hBridge8
  have hInt11 : (897896380994598651427161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (897896380994598651427161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (806217911003197458327885868575087309902088519921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (23085059487148079970649 : Int) * (23085059487148079970649 : Int) * (806217911003197458327885868575087309902088519921 : Int) = (532919971525165573031552685671833408701481201 : Int) * 897896380994598651427161 * 897896380994598651427161 := rfl
  have hBridge15 : (q11EdgeS000G020082E0LogP1 * (q11EdgeS000G020082E0LogY ^ 2)) = N3.frac (532919971525165573031552685671833408701481201) (806217911003197458327885868575087309902088519921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (806217911003197458327885868575087309902088519921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (806217911003197458327885868575087309902088519921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (532919971525165573031552685671833408701481201 : Int) * 806217911003197458327885868575087309902088519921 = (532919971525165573031552685671833408701481201 : Int) * 806217911003197458327885868575087309902088519921 := rfl
  have hBridge19 : (q11EdgeS000G020082E0LogP1 * (q11EdgeS000G020082E0LogY ^ 2)) = q11EdgeS000G020082E0LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G020082E0LogY ^ 2) 1 q11EdgeS000G020082E0LogP1 q11EdgeS000G020082E0LogP2 q11EdgeS000G020082E0LogP1_exact hBridge19
theorem q11EdgeS000G020082E0LogP3_exact : (q11EdgeS000G020082E0LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G020082E0LogP3 := by
  have hBridge1 : q11EdgeS000G020082E0LogP3 = N3.frac (12302489244547708144699549110528264387872859164103736844446905269449) (723900144582796413298012672268307483808566622618862840361099260828974281) := rfl
  have hBridge2 : q11EdgeS000G020082E0LogP2 = N3.frac (532919971525165573031552685671833408701481201) (806217911003197458327885868575087309902088519921) := rfl
  have hBridge3 : q11EdgeS000G020082E0LogY = N3.frac (-151937682907) (947573944869) := rfl
  have hInt4 : (947573944869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (947573944869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (897896380994598651427161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-151937682907 : Int) * (-151937682907 : Int) * (897896380994598651427161 : Int) = (23085059487148079970649 : Int) * 947573944869 * 947573944869 := rfl
  have hBridge8 : (q11EdgeS000G020082E0LogY * q11EdgeS000G020082E0LogY) = N3.frac (23085059487148079970649) (897896380994598651427161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G020082E0LogY ^ 2) = (q11EdgeS000G020082E0LogY * q11EdgeS000G020082E0LogY) := pow_two q11EdgeS000G020082E0LogY
  have hBridge10 : (q11EdgeS000G020082E0LogY ^ 2) = N3.frac (23085059487148079970649) (897896380994598651427161) := hBridge9.trans hBridge8
  have hInt11 : (806217911003197458327885868575087309902088519921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (897896380994598651427161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (723900144582796413298012672268307483808566622618862840361099260828974281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (532919971525165573031552685671833408701481201 : Int) * (23085059487148079970649 : Int) * (723900144582796413298012672268307483808566622618862840361099260828974281 : Int) = (12302489244547708144699549110528264387872859164103736844446905269449 : Int) * 806217911003197458327885868575087309902088519921 * 897896380994598651427161 := rfl
  have hBridge15 : (q11EdgeS000G020082E0LogP2 * (q11EdgeS000G020082E0LogY ^ 2)) = N3.frac (12302489244547708144699549110528264387872859164103736844446905269449) (723900144582796413298012672268307483808566622618862840361099260828974281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (723900144582796413298012672268307483808566622618862840361099260828974281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (723900144582796413298012672268307483808566622618862840361099260828974281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (12302489244547708144699549110528264387872859164103736844446905269449 : Int) * 723900144582796413298012672268307483808566622618862840361099260828974281 = (12302489244547708144699549110528264387872859164103736844446905269449 : Int) * 723900144582796413298012672268307483808566622618862840361099260828974281 := rfl
  have hBridge19 : (q11EdgeS000G020082E0LogP2 * (q11EdgeS000G020082E0LogY ^ 2)) = q11EdgeS000G020082E0LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G020082E0LogY ^ 2) 2 q11EdgeS000G020082E0LogP2 q11EdgeS000G020082E0LogP3 q11EdgeS000G020082E0LogP2_exact hBridge19
theorem q11EdgeS000G020082E0LogP4_exact : (q11EdgeS000G020082E0LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G020082E0LogP4 := by
  have hBridge1 : q11EdgeS000G020082E0LogP4 = N3.frac (284003696050383285176145757763970248866119154643548985029614665784600846323601891356402401) (649987320022359617347245619757813441958376707986310262268247114380685553472085262951260413846241) := rfl
  have hBridge2 : q11EdgeS000G020082E0LogP3 = N3.frac (12302489244547708144699549110528264387872859164103736844446905269449) (723900144582796413298012672268307483808566622618862840361099260828974281) := rfl
  have hBridge3 : q11EdgeS000G020082E0LogY = N3.frac (-151937682907) (947573944869) := rfl
  have hInt4 : (947573944869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (947573944869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (897896380994598651427161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-151937682907 : Int) * (-151937682907 : Int) * (897896380994598651427161 : Int) = (23085059487148079970649 : Int) * 947573944869 * 947573944869 := rfl
  have hBridge8 : (q11EdgeS000G020082E0LogY * q11EdgeS000G020082E0LogY) = N3.frac (23085059487148079970649) (897896380994598651427161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G020082E0LogY ^ 2) = (q11EdgeS000G020082E0LogY * q11EdgeS000G020082E0LogY) := pow_two q11EdgeS000G020082E0LogY
  have hBridge10 : (q11EdgeS000G020082E0LogY ^ 2) = N3.frac (23085059487148079970649) (897896380994598651427161) := hBridge9.trans hBridge8
  have hInt11 : (723900144582796413298012672268307483808566622618862840361099260828974281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (897896380994598651427161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (649987320022359617347245619757813441958376707986310262268247114380685553472085262951260413846241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (12302489244547708144699549110528264387872859164103736844446905269449 : Int) * (23085059487148079970649 : Int) * (649987320022359617347245619757813441958376707986310262268247114380685553472085262951260413846241 : Int) = (284003696050383285176145757763970248866119154643548985029614665784600846323601891356402401 : Int) * 723900144582796413298012672268307483808566622618862840361099260828974281 * 897896380994598651427161 := rfl
  have hBridge15 : (q11EdgeS000G020082E0LogP3 * (q11EdgeS000G020082E0LogY ^ 2)) = N3.frac (284003696050383285176145757763970248866119154643548985029614665784600846323601891356402401) (649987320022359617347245619757813441958376707986310262268247114380685553472085262951260413846241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (649987320022359617347245619757813441958376707986310262268247114380685553472085262951260413846241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (649987320022359617347245619757813441958376707986310262268247114380685553472085262951260413846241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (284003696050383285176145757763970248866119154643548985029614665784600846323601891356402401 : Int) * 649987320022359617347245619757813441958376707986310262268247114380685553472085262951260413846241 = (284003696050383285176145757763970248866119154643548985029614665784600846323601891356402401 : Int) * 649987320022359617347245619757813441958376707986310262268247114380685553472085262951260413846241 := rfl
  have hBridge19 : (q11EdgeS000G020082E0LogP3 * (q11EdgeS000G020082E0LogY ^ 2)) = q11EdgeS000G020082E0LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G020082E0LogY ^ 2) 3 q11EdgeS000G020082E0LogP3 q11EdgeS000G020082E0LogP4 q11EdgeS000G020082E0LogP3_exact hBridge19
theorem q11EdgeS000G020082E0LogP5_exact : (q11EdgeS000G020082E0LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G020082E0LogP5 := by
  have hBridge1 : q11EdgeS000G020082E0LogP5 = N3.frac (6556242217893020346417158365458029160977189562098284750157280442085513146036058551948040073022645241338313128249) (583621262340454731413270443809915014732213539040060693640896939227458558419321046219777232424834969876276369659865151801) := rfl
  have hBridge2 : q11EdgeS000G020082E0LogP4 = N3.frac (284003696050383285176145757763970248866119154643548985029614665784600846323601891356402401) (649987320022359617347245619757813441958376707986310262268247114380685553472085262951260413846241) := rfl
  have hBridge3 : q11EdgeS000G020082E0LogY = N3.frac (-151937682907) (947573944869) := rfl
  have hInt4 : (947573944869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (947573944869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (897896380994598651427161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-151937682907 : Int) * (-151937682907 : Int) * (897896380994598651427161 : Int) = (23085059487148079970649 : Int) * 947573944869 * 947573944869 := rfl
  have hBridge8 : (q11EdgeS000G020082E0LogY * q11EdgeS000G020082E0LogY) = N3.frac (23085059487148079970649) (897896380994598651427161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G020082E0LogY ^ 2) = (q11EdgeS000G020082E0LogY * q11EdgeS000G020082E0LogY) := pow_two q11EdgeS000G020082E0LogY
  have hBridge10 : (q11EdgeS000G020082E0LogY ^ 2) = N3.frac (23085059487148079970649) (897896380994598651427161) := hBridge9.trans hBridge8
  have hInt11 : (649987320022359617347245619757813441958376707986310262268247114380685553472085262951260413846241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (897896380994598651427161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (583621262340454731413270443809915014732213539040060693640896939227458558419321046219777232424834969876276369659865151801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (284003696050383285176145757763970248866119154643548985029614665784600846323601891356402401 : Int) * (23085059487148079970649 : Int) * (583621262340454731413270443809915014732213539040060693640896939227458558419321046219777232424834969876276369659865151801 : Int) = (6556242217893020346417158365458029160977189562098284750157280442085513146036058551948040073022645241338313128249 : Int) * 649987320022359617347245619757813441958376707986310262268247114380685553472085262951260413846241 * 897896380994598651427161 := rfl
  have hBridge15 : (q11EdgeS000G020082E0LogP4 * (q11EdgeS000G020082E0LogY ^ 2)) = N3.frac (6556242217893020346417158365458029160977189562098284750157280442085513146036058551948040073022645241338313128249) (583621262340454731413270443809915014732213539040060693640896939227458558419321046219777232424834969876276369659865151801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (583621262340454731413270443809915014732213539040060693640896939227458558419321046219777232424834969876276369659865151801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (583621262340454731413270443809915014732213539040060693640896939227458558419321046219777232424834969876276369659865151801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6556242217893020346417158365458029160977189562098284750157280442085513146036058551948040073022645241338313128249 : Int) * 583621262340454731413270443809915014732213539040060693640896939227458558419321046219777232424834969876276369659865151801 = (6556242217893020346417158365458029160977189562098284750157280442085513146036058551948040073022645241338313128249 : Int) * 583621262340454731413270443809915014732213539040060693640896939227458558419321046219777232424834969876276369659865151801 := rfl
  have hBridge19 : (q11EdgeS000G020082E0LogP4 * (q11EdgeS000G020082E0LogY ^ 2)) = q11EdgeS000G020082E0LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G020082E0LogY ^ 2) 4 q11EdgeS000G020082E0LogP4 q11EdgeS000G020082E0LogP5 q11EdgeS000G020082E0LogP4_exact hBridge19
theorem q11EdgeS000G020082E0LogP6_exact : (q11EdgeS000G020082E0LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G020082E0LogP6 := by
  have hBridge1 : q11EdgeS000G020082E0LogP6 = N3.frac (151351241612212038654334781299617701806006129864713272324559774780342263703160614449748708019855700510178699181910942077773283292763601) (524031419326993551357881436090733190272437996216650991581657650088666776346725331278152491579732623863858182513529795824467679543462478559466961) := rfl
  have hBridge2 : q11EdgeS000G020082E0LogP5 = N3.frac (6556242217893020346417158365458029160977189562098284750157280442085513146036058551948040073022645241338313128249) (583621262340454731413270443809915014732213539040060693640896939227458558419321046219777232424834969876276369659865151801) := rfl
  have hBridge3 : q11EdgeS000G020082E0LogY = N3.frac (-151937682907) (947573944869) := rfl
  have hInt4 : (947573944869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (947573944869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (897896380994598651427161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-151937682907 : Int) * (-151937682907 : Int) * (897896380994598651427161 : Int) = (23085059487148079970649 : Int) * 947573944869 * 947573944869 := rfl
  have hBridge8 : (q11EdgeS000G020082E0LogY * q11EdgeS000G020082E0LogY) = N3.frac (23085059487148079970649) (897896380994598651427161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G020082E0LogY ^ 2) = (q11EdgeS000G020082E0LogY * q11EdgeS000G020082E0LogY) := pow_two q11EdgeS000G020082E0LogY
  have hBridge10 : (q11EdgeS000G020082E0LogY ^ 2) = N3.frac (23085059487148079970649) (897896380994598651427161) := hBridge9.trans hBridge8
  have hInt11 : (583621262340454731413270443809915014732213539040060693640896939227458558419321046219777232424834969876276369659865151801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (897896380994598651427161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (524031419326993551357881436090733190272437996216650991581657650088666776346725331278152491579732623863858182513529795824467679543462478559466961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6556242217893020346417158365458029160977189562098284750157280442085513146036058551948040073022645241338313128249 : Int) * (23085059487148079970649 : Int) * (524031419326993551357881436090733190272437996216650991581657650088666776346725331278152491579732623863858182513529795824467679543462478559466961 : Int) = (151351241612212038654334781299617701806006129864713272324559774780342263703160614449748708019855700510178699181910942077773283292763601 : Int) * 583621262340454731413270443809915014732213539040060693640896939227458558419321046219777232424834969876276369659865151801 * 897896380994598651427161 := rfl
  have hBridge15 : (q11EdgeS000G020082E0LogP5 * (q11EdgeS000G020082E0LogY ^ 2)) = N3.frac (151351241612212038654334781299617701806006129864713272324559774780342263703160614449748708019855700510178699181910942077773283292763601) (524031419326993551357881436090733190272437996216650991581657650088666776346725331278152491579732623863858182513529795824467679543462478559466961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (524031419326993551357881436090733190272437996216650991581657650088666776346725331278152491579732623863858182513529795824467679543462478559466961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (524031419326993551357881436090733190272437996216650991581657650088666776346725331278152491579732623863858182513529795824467679543462478559466961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (151351241612212038654334781299617701806006129864713272324559774780342263703160614449748708019855700510178699181910942077773283292763601 : Int) * 524031419326993551357881436090733190272437996216650991581657650088666776346725331278152491579732623863858182513529795824467679543462478559466961 = (151351241612212038654334781299617701806006129864713272324559774780342263703160614449748708019855700510178699181910942077773283292763601 : Int) * 524031419326993551357881436090733190272437996216650991581657650088666776346725331278152491579732623863858182513529795824467679543462478559466961 := rfl
  have hBridge19 : (q11EdgeS000G020082E0LogP5 * (q11EdgeS000G020082E0LogY ^ 2)) = q11EdgeS000G020082E0LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G020082E0LogY ^ 2) 5 q11EdgeS000G020082E0LogP5 q11EdgeS000G020082E0LogP6 q11EdgeS000G020082E0LogP5_exact hBridge19
def q11EdgeS000G020082E0LogPositive : QI := ⟨((1930700945031 : Rat) / 1099511627776), ((965350472621 : Rat) / 549755813888)⟩
theorem q11EdgeS000G020082E0LogPositive_exact : logPos q11EdgeS000G020082E0LogArgument q11EdgeS000G020082E0LogK = q11EdgeS000G020082E0LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G020082E0LogArgument q11EdgeS000G020082E0LogK q11EdgeS000G020082E0LogDown q11EdgeS000G020082E0LogUp q11EdgeS000G020082E0LogY q11EdgeS000G020082E0LogH0 q11EdgeS000G020082E0LogP6 q11EdgeS000G020082E0LogPositive
    q11EdgeS000G020082E0LogDown_exact q11EdgeS000G020082E0LogUp_exact q11EdgeS000G020082E0LogY_exact q11EdgeS000G020082E0LogH0_exact q11EdgeS000G020082E0LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G020082E0LogDown = N3.frac (397818130981) (549755813888) := rfl
  have hBridge5 : q11EdgeS000G020082E0LogUp = N3.frac (795636261963) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G020082E0LogY = N3.frac (-151937682907) (947573944869) := rfl
  have hBridge7 : q11EdgeS000G020082E0LogH0 = N3.frac (75550029642561166068173279793229103058820074396792446797638865655756187675927969652472438796067993006160398120565954291684) (74898062000358357198036373622272426890634070843474455683915107200857181663812867598204744827853821134122134106349361147795) := rfl
  have hBridge8 : q11EdgeS000G020082E0LogP6 = N3.frac (151351241612212038654334781299617701806006129864713272324559774780342263703160614449748708019855700510178699181910942077773283292763601) (524031419326993551357881436090733190272437996216650991581657650088666776346725331278152491579732623863858182513529795824467679543462478559466961) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (397818130981 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 397818130980 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G020082E0LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (947573944869 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 947573944868 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-151937682907 : Int) * 1 < (0 : Int) * 947573944869 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 151937682906 rfl
  have hBridge16 : q11EdgeS000G020082E0LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G020082E0LogY) = N3.frac (151937682907) (947573944869) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-151937682907) (947573944869))
  have hInt18 : (947573944869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (74898062000358357198036373622272426890634070843474455683915107200857181663812867598204744827853821134122134106349361147795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (70971452072722513821815528013807858468964522137887504198639957480821267967448531893834059318882969602935634158402514123114069890913855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-151937682907 : Int) * (75550029642561166068173279793229103058820074396792446797638865655756187675927969652472438796067993006160398120565954291684 : Int) * (70971452072722513821815528013807858468964522137887504198639957480821267967448531893834059318882969602935634158402514123114069890913855 : Int) = (-11478896447445909001418279729953833986155028233266000079432321566303456262408325130029676394353943559781892267223428718549739379045388 : Int) * 947573944869 * 74898062000358357198036373622272426890634070843474455683915107200857181663812867598204744827853821134122134106349361147795 := rfl
  have hBridge22 : (q11EdgeS000G020082E0LogY * q11EdgeS000G020082E0LogH0) = N3.frac (-11478896447445909001418279729953833986155028233266000079432321566303456262408325130029676394353943559781892267223428718549739379045388) (70971452072722513821815528013807858468964522137887504198639957480821267967448531893834059318882969602935634158402514123114069890913855) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (70971452072722513821815528013807858468964522137887504198639957480821267967448531893834059318882969602935634158402514123114069890913855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (70971452072722513821815528013807858468964522137887504198639957480821267967448531893834059318882969602935634158402514123114069890913855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-11478896447445909001418279729953833986155028233266000079432321566303456262408325130029676394353943559781892267223428718549739379045388 : Int) * (70971452072722513821815528013807858468964522137887504198639957480821267967448531893834059318882969602935634158402514123114069890913855 : Int) = (-22957792894891818002836559459907667972310056466532000158864643132606912524816650260059352788707887119563784534446857437099478758090776 : Int) * 1 * 70971452072722513821815528013807858468964522137887504198639957480821267967448531893834059318882969602935634158402514123114069890913855 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G020082E0LogY * q11EdgeS000G020082E0LogH0)) = N3.frac (-22957792894891818002836559459907667972310056466532000158864643132606912524816650260059352788707887119563784534446857437099478758090776) (70971452072722513821815528013807858468964522137887504198639957480821267967448531893834059318882969602935634158402514123114069890913855) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (947573944869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (524031419326993551357881436090733190272437996216650991581657650088666776346725331278152491579732623863858182513529795824467679543462478559466961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (496558519246980408517911664010878958921003648917217677276811849236750424891683862289249830360348548042932267198710022595162963376989273747878440640640973109 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (151937682907 : Int) * (151351241612212038654334781299617701806006129864713272324559774780342263703160614449748708019855700510178699181910942077773283292763601 : Int) * (496558519246980408517911664010878958921003648917217677276811849236750424891683862289249830360348548042932267198710022595162963376989273747878440640640973109 : Int) = (22995956955657016187910344982122507737325040587483067978923301848942978439461393011957201484953763284011889322206925027726360849572196856449468107 : Int) * 947573944869 * 524031419326993551357881436090733190272437996216650991581657650088666776346725331278152491579732623863858182513529795824467679543462478559466961 := rfl
  have hBridge32 : ((-q11EdgeS000G020082E0LogY) * q11EdgeS000G020082E0LogP6) = N3.frac (22995956955657016187910344982122507737325040587483067978923301848942978439461393011957201484953763284011889322206925027726360849572196856449468107) (496558519246980408517911664010878958921003648917217677276811849236750424891683862289249830360348548042932267198710022595162963376989273747878440640640973109) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (947573944869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (947573944869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (897896380994598651427161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-151937682907 : Int) * (-151937682907 : Int) * (897896380994598651427161 : Int) = (23085059487148079970649 : Int) * 947573944869 * 947573944869 := rfl
  have hBridge37 : (q11EdgeS000G020082E0LogY * q11EdgeS000G020082E0LogY) = N3.frac (23085059487148079970649) (897896380994598651427161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G020082E0LogY ^ 2) = (q11EdgeS000G020082E0LogY * q11EdgeS000G020082E0LogY) := pow_two q11EdgeS000G020082E0LogY
  have hBridge39 : (q11EdgeS000G020082E0LogY ^ 2) = N3.frac (23085059487148079970649) (897896380994598651427161) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (897896380994598651427161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (897896380994598651427161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 897896380994598651427161 - (23085059487148079970649 : Int) * 1) * (897896380994598651427161 : Int) = (874811321507450571456512 : Int) * 1 * 897896380994598651427161 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G020082E0LogY ^ 2)) = N3.frac (874811321507450571456512) (897896380994598651427161) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (496558519246980408517911664010878958921003648917217677276811849236750424891683862289249830360348548042932267198710022595162963376989273747878440640640973109 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (897896380994598651427161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (483791920340579799695880727575040060398809104695442576522615747611094517604830909875839356824971739132051758631574491005712118770029529725207652251444707328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (874811321507450571456512 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (22995956955657016187910344982122507737325040587483067978923301848942978439461393011957201484953763284011889322206925027726360849572196856449468107 : Int) * 897896380994598651427161 * (483791920340579799695880727575040060398809104695442576522615747611094517604830909875839356824971739132051758631574491005712118770029529725207652251444707328 : Int) = (22995956955657016187910344982122507737325040587483067978923301848942978439461393011957201484953763284011889322206925027726360849572196856449468107 : Int) * 496558519246980408517911664010878958921003648917217677276811849236750424891683862289249830360348548042932267198710022595162963376989273747878440640640973109 * (874811321507450571456512 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G020082E0LogY) * q11EdgeS000G020082E0LogP6) / ((1 : Rat) - (q11EdgeS000G020082E0LogY ^ 2))) = N3.frac (22995956955657016187910344982122507737325040587483067978923301848942978439461393011957201484953763284011889322206925027726360849572196856449468107) (483791920340579799695880727575040060398809104695442576522615747611094517604830909875839356824971739132051758631574491005712118770029529725207652251444707328) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (483791920340579799695880727575040060398809104695442576522615747611094517604830909875839356824971739132051758631574491005712118770029529725207652251444707328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (241895960170289899847940363787520030199404552347721288261307873805547258802415454937919678412485869566025879315787245502856059385014764862603826125722353664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (22995956955657016187910344982122507737325040587483067978923301848942978439461393011957201484953763284011889322206925027726360849572196856449468107 : Int) * (241895960170289899847940363787520030199404552347721288261307873805547258802415454937919678412485869566025879315787245502856059385014764862603826125722353664 : Int) = (22995956955657016187910344982122507737325040587483067978923301848942978439461393011957201484953763284011889322206925027726360849572196856449468107 : Int) * 1 * 483791920340579799695880727575040060398809104695442576522615747611094517604830909875839356824971739132051758631574491005712118770029529725207652251444707328 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G020082E0LogY) * q11EdgeS000G020082E0LogP6) / ((1 : Rat) - (q11EdgeS000G020082E0LogY ^ 2)))) = N3.frac (22995956955657016187910344982122507737325040587483067978923301848942978439461393011957201484953763284011889322206925027726360849572196856449468107) (241895960170289899847940363787520030199404552347721288261307873805547258802415454937919678412485869566025879315787245502856059385014764862603826125722353664) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge61 : (q11EdgeS000G020082E0LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS000G020082E0LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS000G020082E0LogK : Rat) = N3.frac (3) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (3 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G020082E0LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((795636261963 : Int) * 549755813888 - (397818130981 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS000G020082E0LogUp - q11EdgeS000G020082E0LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (795636261962 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (397818130981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (795636261962 : Int) = (1 : Int) * 1099511627776 * (397818130981 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G020082E0LogUp - q11EdgeS000G020082E0LogDown) / q11EdgeS000G020082E0LogDown) = N3.frac (1) (795636261962) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (70971452072722513821815528013807858468964522137887504198639957480821267967448531893834059318882969602935634158402514123114069890913855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (241895960170289899847940363787520030199404552347721288261307873805547258802415454937919678412485869566025879315787245502856059385014764862603826125722353664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (93129944665561611441457040058195211626770752653872695980603531415135694638929950151099076188807059782919963536578089518599582863230684472102473058403106160640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-22957792894891818002836559459907667972310056466532000158864643132606912524816650260059352788707887119563784534446857437099478758090776 : Int) * 241895960170289899847940363787520030199404552347721288261307873805547258802415454937919678412485869566025879315787245502856059385014764862603826125722353664 - (22995956955657016187910344982122507737325040587483067978923301848942978439461393011957201484953763284011889322206925027726360849572196856449468107 : Int) * 70971452072722513821815528013807858468964522137887504198639957480821267967448531893834059318882969602935634158402514123114069890913855) * (93129944665561611441457040058195211626770752653872695980603531415135694638929950151099076188807059782919963536578089518599582863230684472102473058403106160640 : Int) = (-30125605720765449302497155692871311160020875085460097144342535202485733680006829011915771779800667058044630199810019473799664338341592005678978386502993721163 : Int) * 70971452072722513821815528013807858468964522137887504198639957480821267967448531893834059318882969602935634158402514123114069890913855 * 241895960170289899847940363787520030199404552347721288261307873805547258802415454937919678412485869566025879315787245502856059385014764862603826125722353664 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G020082E0LogY * q11EdgeS000G020082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS000G020082E0LogY) * q11EdgeS000G020082E0LogP6) / ((1 : Rat) - (q11EdgeS000G020082E0LogY ^ 2))))) = N3.frac (-30125605720765449302497155692871311160020875085460097144342535202485733680006829011915771779800667058044630199810019473799664338341592005678978386502993721163) (93129944665561611441457040058195211626770752653872695980603531415135694638929950151099076188807059782919963536578089518599582863230684472102473058403106160640) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G020082E0LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (93129944665561611441457040058195211626770752653872695980603531415135694638929950151099076188807059782919963536578089518599582863230684472102473058403106160640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (8881563631588135856767372136897584116627764954936284635601380483163423026936526312932880038147645929615017274530228568897207533190792510233161264267264000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-30125605720765449302497155692871311160020875085460097144342535202485733680006829011915771779800667058044630199810019473799664338341592005678978386502993721163 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 93129944665561611441457040058195211626770752653872695980603531415135694638929950151099076188807059782919963536578089518599582863230684472102473058403106160640) * (8881563631588135856767372136897584116627764954936284635601380483163423026936526312932880038147645929615017274530228568897207533190792510233161264267264000000000000000000000 : Int) = (15595690726389675140709480937726516566836781351364885692158855844059320867051364871723127460123662038547115619680326159259952420497640218437231488686716178699210143919028389 : Int) * 93129944665561611441457040058195211626770752653872695980603531415135694638929950151099076188807059782919963536578089518599582863230684472102473058403106160640 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G020082E0LogY * q11EdgeS000G020082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS000G020082E0LogY) * q11EdgeS000G020082E0LogP6) / ((1 : Rat) - (q11EdgeS000G020082E0LogY ^ 2))))) + ((q11EdgeS000G020082E0LogK : Rat) * L2.lo)) = N3.frac (15595690726389675140709480937726516566836781351364885692158855844059320867051364871723127460123662038547115619680326159259952420497640218437231488686716178699210143919028389) (8881563631588135856767372136897584116627764954936284635601380483163423026936526312932880038147645929615017274530228568897207533190792510233161264267264000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (70971452072722513821815528013807858468964522137887504198639957480821267967448531893834059318882969602935634158402514123114069890913855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (241895960170289899847940363787520030199404552347721288261307873805547258802415454937919678412485869566025879315787245502856059385014764862603826125722353664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (93129944665561611441457040058195211626770752653872695980603531415135694638929950151099076188807059782919963536578089518599582863230684472102473058403106160640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-22957792894891818002836559459907667972310056466532000158864643132606912524816650260059352788707887119563784534446857437099478758090776 : Int) * 241895960170289899847940363787520030199404552347721288261307873805547258802415454937919678412485869566025879315787245502856059385014764862603826125722353664 + (22995956955657016187910344982122507737325040587483067978923301848942978439461393011957201484953763284011889322206925027726360849572196856449468107 : Int) * 70971452072722513821815528013807858468964522137887504198639957480821267967448531893834059318882969602935634158402514123114069890913855) * (93129944665561611441457040058195211626770752653872695980603531415135694638929950151099076188807059782919963536578089518599582863230684472102473058403106160640 : Int) = (-30125605703058562446641253228180345523786544127719815891980572858714791256320735613530499160593621914630232471120864695700332066992294151508386807036903278773 : Int) * 70971452072722513821815528013807858468964522137887504198639957480821267967448531893834059318882969602935634158402514123114069890913855 * 241895960170289899847940363787520030199404552347721288261307873805547258802415454937919678412485869566025879315787245502856059385014764862603826125722353664 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G020082E0LogY * q11EdgeS000G020082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS000G020082E0LogY) * q11EdgeS000G020082E0LogP6) / ((1 : Rat) - (q11EdgeS000G020082E0LogY ^ 2))))) = N3.frac (-30125605703058562446641253228180345523786544127719815891980572858714791256320735613530499160593621914630232471120864695700332066992294151508386807036903278773) (93129944665561611441457040058195211626770752653872695980603531415135694638929950151099076188807059782919963536578089518599582863230684472102473058403106160640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (93129944665561611441457040058195211626770752653872695980603531415135694638929950151099076188807059782919963536578089518599582863230684472102473058403106160640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (795636261962 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (93129944665561611441457040058195211626770752653872695980603531415135694638929950151099076188807059782919963536578089518599582863230684472102473058403106160640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-30125605703058562446641253228180345523786544127719815891980572858714791256320735613530499160593621914630232471120864695700332066992294151508386807036903278773 : Int) * 795636261962 + (1 : Int) * 93129944665561611441457040058195211626770752653872695980603531415135694638929950151099076188807059782919963536578089518599582863230684472102473058403106160640) * (93129944665561611441457040058195211626770752653872695980603531415135694638929950151099076188807059782919963536578089518599582863230684472102473058403106160640 : Int) = (-30125605702941511541450094977730064948747461917715848178611038842819666275178095782564184727167485506761230337477611964447842102795320181130556421842041424053 : Int) * 93129944665561611441457040058195211626770752653872695980603531415135694638929950151099076188807059782919963536578089518599582863230684472102473058403106160640 * 795636261962 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G020082E0LogY * q11EdgeS000G020082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS000G020082E0LogY) * q11EdgeS000G020082E0LogP6) / ((1 : Rat) - (q11EdgeS000G020082E0LogY ^ 2))))) + ((q11EdgeS000G020082E0LogUp - q11EdgeS000G020082E0LogDown) / q11EdgeS000G020082E0LogDown)) = N3.frac (-30125605702941511541450094977730064948747461917715848178611038842819666275178095782564184727167485506761230337477611964447842102795320181130556421842041424053) (93129944665561611441457040058195211626770752653872695980603531415135694638929950151099076188807059782919963536578089518599582863230684472102473058403106160640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G020082E0LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (93129944665561611441457040058195211626770752653872695980603531415135694638929950151099076188807059782919963536578089518599582863230684472102473058403106160640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (8881563631588135856767372136897584116627764954936284635601380483163423026936526312932880038147645929615017274530228568897207533190792510233161264267264000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-30125605702941511541450094977730064948747461917715848178611038842819666275178095782564184727167485506761230337477611964447842102795320181130556421842041424053 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 93129944665561611441457040058195211626770752653872695980603531415135694638929950151099076188807059782919963536578089518599582863230684472102473058403106160640) * (8881563631588135856767372136897584116627764954936284635601380483163423026936526312932880038147645929615017274530228568897207533190792510233161264267264000000000000000000000 : Int) = (15595690728089498306729535807296097698352072974281949843981118476203074442640596727458619607240320382981538788902092506067487794772466849325619236761309183929761617457923931 : Int) * 93129944665561611441457040058195211626770752653872695980603531415135694638929950151099076188807059782919963536578089518599582863230684472102473058403106160640 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G020082E0LogY * q11EdgeS000G020082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS000G020082E0LogY) * q11EdgeS000G020082E0LogP6) / ((1 : Rat) - (q11EdgeS000G020082E0LogY ^ 2))))) + ((q11EdgeS000G020082E0LogUp - q11EdgeS000G020082E0LogDown) / q11EdgeS000G020082E0LogDown)) + ((q11EdgeS000G020082E0LogK : Rat) * L2.hi)) = N3.frac (15595690728089498306729535807296097698352072974281949843981118476203074442640596727458619607240320382981538788902092506067487794772466849325619236761309183929761617457923931) (8881563631588135856767372136897584116627764954936284635601380483163423026936526312932880038147645929615017274530228568897207533190792510233161264267264000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (8881563631588135856767372136897584116627764954936284635601380483163423026936526312932880038147645929615017274530228568897207533190792510233161264267264000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1930700945031 : Int) * 8881563631588135856767372136897584116627764954936284635601380483163423026936526312932880038147645929615017274530228568897207533190792510233161264267264000000000000000000000 ≤ (15595690726389675140709480937726516566836781351364885692158855844059320867051364871723127460123662038547115619680326159259952420497640218437231488686716178699210143919028389 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3605331612940987921101560686899443598978592366165262823574083517551954278891780741876851241343191119488091584231223561276226205723409933425697592917859625902131929744932864 rfl
  have hInt115 : (15595690726389675140709480937726516566836781351364885692158855844059320867051364871723127460123662038547115619680326159259952420497640218437231488686716178699210143919028389 : Int) * 1099511627776 < ((1930700945031 : Int)+1) * 8881563631588135856767372136897584116627764954936284635601380483163423026936526312932880038147645929615017274530228568897207533190792510233161264267264000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5276232018647147935665811449998140517649172588771021812027296965611468748044745571056028796804454810126925690299005007620981327467382576807463671349404374097868070255067135 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G020082E0LogY * q11EdgeS000G020082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS000G020082E0LogY) * q11EdgeS000G020082E0LogP6) / ((1 : Rat) - (q11EdgeS000G020082E0LogY ^ 2))))) + ((q11EdgeS000G020082E0LogK : Rat) * L2.lo))) = N3.frac (1930700945031) 1099511627776 := root129_rdn_cert (1930700945031 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (8881563631588135856767372136897584116627764954936284635601380483163423026936526312932880038147645929615017274530228568897207533190792510233161264267264000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1930700945242 : Int)-1) * 8881563631588135856767372136897584116627764954936284635601380483163423026936526312932880038147645929615017274530228568897207533190792510233161264267264000000000000000000000 < (15595690728089498306729535807296097698352072974281949843981118476203074442640596727458619607240320382981538788902092506067487794772466849325619236761309183929761617457923931 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7452305181496879101238930345281004856025942846658272651040976379969694659425427398674324485083434778967483041173384444478668743942116646212597146539752462808560563394707455 rfl
  have hInt119 : (15595690728089498306729535807296097698352072974281949843981118476203074442640596727458619607240320382981538788902092506067487794772466849325619236761309183929761617457923931 : Int) * 1099511627776 ≤ (1930700945242 : Int) * 8881563631588135856767372136897584116627764954936284635601380483163423026936526312932880038147645929615017274530228568897207533190792510233161264267264000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1429258450091256755528441791616579260601822108278011984560404103193728367511098914258555553064211150647534233356844124418538789248675864020564117727511537191439436605292544 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G020082E0LogY * q11EdgeS000G020082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS000G020082E0LogY) * q11EdgeS000G020082E0LogP6) / ((1 : Rat) - (q11EdgeS000G020082E0LogY ^ 2))))) + ((q11EdgeS000G020082E0LogUp - q11EdgeS000G020082E0LogDown) / q11EdgeS000G020082E0LogDown)) + ((q11EdgeS000G020082E0LogK : Rat) * L2.hi))) = N3.frac (1930700945242) 1099511627776 := root129_rup_cert (1930700945242 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G020082E0LogPositive.lo = N3.frac (1930700945031) (1099511627776) := rfl
  have hBridge122 : q11EdgeS000G020082E0LogPositive.hi = N3.frac (965350472621) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1930700945031 : Int) * 1099511627776 = (1930700945031 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G020082E0LogY * q11EdgeS000G020082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS000G020082E0LogY) * q11EdgeS000G020082E0LogP6) / ((1 : Rat) - (q11EdgeS000G020082E0LogY ^ 2))))) + ((q11EdgeS000G020082E0LogK : Rat) * L2.lo))) = q11EdgeS000G020082E0LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1930700945242 : Int) * 549755813888 = (965350472621 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G020082E0LogY * q11EdgeS000G020082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS000G020082E0LogY) * q11EdgeS000G020082E0LogP6) / ((1 : Rat) - (q11EdgeS000G020082E0LogY ^ 2))))) + ((q11EdgeS000G020082E0LogUp - q11EdgeS000G020082E0LogDown) / q11EdgeS000G020082E0LogDown)) + ((q11EdgeS000G020082E0LogK : Rat) * L2.hi))) = q11EdgeS000G020082E0LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G020082E0LogValue : QI := ⟨((1930700945031 : Rat) / 1099511627776), ((965350472621 : Rat) / 549755813888)⟩
theorem q11EdgeS000G020082E0LogValue_exact : logI q11EdgeS000G020082E0LogArgument = q11EdgeS000G020082E0LogValue := by
  refine q11LogI082_exact q11EdgeS000G020082E0LogArgument q11EdgeS000G020082E0LogK q11EdgeS000G020082E0LogPositive q11EdgeS000G020082E0LogValue q11EdgeS000G020082E0LogK_exact q11EdgeS000G020082E0LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G020082E0LogArgument = N3.frac (144796972280728861797369323855767442807025601) (25012364679160488783694082801601540025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25012364679160488783694082801601540025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25012364679160488783694082801601540024999999 rfl
  have hInt7 : (0 : Int) * 25012364679160488783694082801601540025000000 < (144796972280728861797369323855767442807025601 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 144796972280728861797369323855767442807025600 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G020082E0LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G020082E0LogPositive.lo = N3.frac (1930700945031) (1099511627776) := rfl
  have hBridge10 : q11EdgeS000G020082E0LogPositive.hi = N3.frac (965350472621) (549755813888) := rfl
  have hBridge11 : q11EdgeS000G020082E0LogValue.lo = N3.frac (1930700945031) (1099511627776) := rfl
  have hBridge12 : q11EdgeS000G020082E0LogValue.hi = N3.frac (965350472621) (549755813888) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1930700945031 : Int) * 1099511627776 = (1930700945031 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS000G020082E0LogPositive.lo = q11EdgeS000G020082E0LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (965350472621 : Int) * 549755813888 = (965350472621 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS000G020082E0LogPositive.hi = q11EdgeS000G020082E0LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G020082E0AtanMagnitude : Rat := ((12031814305476703188449 : Rat) / 180046658550000000000)
def q11EdgeS000G020082E0AtanReduced : Rat := ((180046658550000000000 : Rat) / 12031814305476703188449)
def q11EdgeS000G020082E0AtanRatio : Rat := ((180046658550000000000 : Rat) / 12031814305476703188449)
def q11EdgeS000G020082E0AtanDown : Rat := ((2056666077 : Rat) / 137438953472)
def q11EdgeS000G020082E0AtanUp : Rat := ((16453328617 : Rat) / 1099511627776)
def q11EdgeS000G020082E0AtanIndex : Nat := 0
theorem q11EdgeS000G020082E0AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G020082E0AtanArgument = q11EdgeS000G020082E0AtanMagnitude := by
  have hBridge1 : q11EdgeS000G020082E0AtanArgument = N3.frac (12031814305476703188449) (180046658550000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (180046658550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 180046658549999999999 rfl
  have hInt5 : (0 : Int) * 180046658550000000000 ≤ (12031814305476703188449 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12031814305476703188449 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G020082E0AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G020082E0AtanMagnitude = N3.frac (12031814305476703188449) (180046658550000000000) := rfl
  have hInt8 : (180046658550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (180046658550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (12031814305476703188449 : Int) * 180046658550000000000 = (12031814305476703188449 : Int) * 180046658550000000000 := rfl
  have hBridge11 : q11EdgeS000G020082E0AtanArgument = q11EdgeS000G020082E0AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G020082E0AtanReduced_exact : q11AtanPArg082 q11EdgeS000G020082E0AtanMagnitude = q11EdgeS000G020082E0AtanReduced := by
  have hBridge1 : q11EdgeS000G020082E0AtanMagnitude = N3.frac (12031814305476703188449) (180046658550000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (180046658550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 180046658549999999999 rfl
  have hInt5 : (1 : Int) * 180046658550000000000 < (12031814305476703188449 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11851767646926703188448 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G020082E0AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (180046658550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (12031814305476703188449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (12031814305476703188449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 180046658550000000000 * (12031814305476703188449 : Int) = (180046658550000000000 : Int) * 1 * (12031814305476703188449 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G020082E0AtanMagnitude) = N3.frac (180046658550000000000) (12031814305476703188449) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G020082E0AtanReduced = N3.frac (180046658550000000000) (12031814305476703188449) := rfl
  have hInt14 : (12031814305476703188449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (12031814305476703188449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (180046658550000000000 : Int) * 12031814305476703188449 = (180046658550000000000 : Int) * 12031814305476703188449 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G020082E0AtanMagnitude) = q11EdgeS000G020082E0AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G020082E0AtanIndex_exact : atIdx q11EdgeS000G020082E0AtanReduced = q11EdgeS000G020082E0AtanIndex := by
  have hBridge1 : q11EdgeS000G020082E0AtanReduced = N3.frac (180046658550000000000) (12031814305476703188449) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (12031814305476703188449 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12031814305476703188448 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (180046658550000000000 : Int) * 8 < (1 : Int) * 12031814305476703188449 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10591441037076703188448 rfl
  have hBridge13 : q11EdgeS000G020082E0AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G020082E0AtanIndex]
theorem q11EdgeS000G020082E0AtanRatio_exact : (q11EdgeS000G020082E0AtanReduced - (q11EdgeS000G020082E0AtanIndex : Rat) / 4) / (1 + q11EdgeS000G020082E0AtanReduced * ((q11EdgeS000G020082E0AtanIndex : Rat) / 4)) = q11EdgeS000G020082E0AtanRatio := by
  have hBridge1 : q11EdgeS000G020082E0AtanReduced = N3.frac (180046658550000000000) (12031814305476703188449) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G020082E0AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G020082E0AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G020082E0AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G020082E0AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (12031814305476703188449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (12031814305476703188449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((180046658550000000000 : Int) * 1 - (0 : Int) * 12031814305476703188449) * (12031814305476703188449 : Int) = (180046658550000000000 : Int) * 12031814305476703188449 * 1 := rfl
  have hBridge16 : (q11EdgeS000G020082E0AtanReduced - ((q11EdgeS000G020082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (180046658550000000000) (12031814305476703188449) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (12031814305476703188449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (180046658550000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 12031814305476703188449 * 1 := rfl
  have hBridge22 : (q11EdgeS000G020082E0AtanReduced * ((q11EdgeS000G020082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G020082E0AtanReduced * ((q11EdgeS000G020082E0AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (12031814305476703188449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (12031814305476703188449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (180046658550000000000 : Int) * 1 * (12031814305476703188449 : Int) = (180046658550000000000 : Int) * 12031814305476703188449 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G020082E0AtanReduced - ((q11EdgeS000G020082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G020082E0AtanReduced * ((q11EdgeS000G020082E0AtanIndex : Rat) / (4 : Rat))))) = N3.frac (180046658550000000000) (12031814305476703188449) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G020082E0AtanRatio = N3.frac (180046658550000000000) (12031814305476703188449) := rfl
  have hInt35 : (12031814305476703188449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (12031814305476703188449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (180046658550000000000 : Int) * 12031814305476703188449 = (180046658550000000000 : Int) * 12031814305476703188449 := rfl
  have hBridge38 : ((q11EdgeS000G020082E0AtanReduced - ((q11EdgeS000G020082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G020082E0AtanReduced * ((q11EdgeS000G020082E0AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G020082E0AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G020082E0AtanDown_exact : rdn q11EdgeS000G020082E0AtanRatio = q11EdgeS000G020082E0AtanDown := by
  have hBridge1 : q11EdgeS000G020082E0AtanRatio = N3.frac (180046658550000000000) (12031814305476703188449) := rfl
  have hInt2 : 0 < (12031814305476703188449 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (16453328616 : Int) * 12031814305476703188449 ≤ (180046658550000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3242161792953627643416 rfl
  have hInt4 : (180046658550000000000 : Int) * 1099511627776 < ((16453328616 : Int)+1) * 12031814305476703188449 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8789652512523075545032 rfl
  have hBridge5 : (rdn q11EdgeS000G020082E0AtanRatio) = N3.frac (16453328616) 1099511627776 := root129_rdn_cert (16453328616 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G020082E0AtanDown = N3.frac (2056666077) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (16453328616 : Int) * 137438953472 = (2056666077 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G020082E0AtanRatio) = q11EdgeS000G020082E0AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G020082E0AtanUp_exact : rup q11EdgeS000G020082E0AtanRatio = q11EdgeS000G020082E0AtanUp := by
  have hBridge1 : q11EdgeS000G020082E0AtanRatio = N3.frac (180046658550000000000) (12031814305476703188449) := rfl
  have hInt2 : 0 < (12031814305476703188449 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((16453328617 : Int)-1) * 12031814305476703188449 < (180046658550000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3242161792953627643415 rfl
  have hInt4 : (180046658550000000000 : Int) * 1099511627776 ≤ (16453328617 : Int) * 12031814305476703188449 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8789652512523075545033 rfl
  have hBridge5 : (rup q11EdgeS000G020082E0AtanRatio) = N3.frac (16453328617) 1099511627776 := root129_rup_cert (16453328617 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G020082E0AtanUp = N3.frac (16453328617) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (16453328617 : Int) * 1099511627776 = (16453328617 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G020082E0AtanRatio) = q11EdgeS000G020082E0AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G020082E0AtanH0 : Rat := ((925820326342113013287850452295814999825923315034282226444359608932112344443161909975724417272508816137116387682213 : Rat) / (385 * 2 ^ 370))
def q11EdgeS000G020082E0AtanH1 : Rat := ((49009593584625986991875765941918063697658279510108214730417810481743467511949183981949703689 : Rat) / (1155 * 2 ^ 296))
def q11EdgeS000G020082E0AtanH2 : Rat := ((518895977949737131305542631374865004667912662415141405292844700362133 : Rat) / (385 * 2 ^ 222))
def q11EdgeS000G020082E0AtanH3 : Rat := ((3924247690556549990786308104711195798176602295 : Rat) / (77 * 2 ^ 148))
def q11EdgeS000G020082E0AtanH4 : Rat := ((207746056368093846273263 : Rat) / (99 * 2 ^ 74))
def q11EdgeS000G020082E0AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G020082E0AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G020082E0AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G020082E0AtanP1 : Rat := ((4229875352282569929 : Rat) / (1 * 2 ^ 74))
def q11EdgeS000G020082E0AtanP2 : Rat := ((17891845495847595059866825780775065041 : Rat) / (1 * 2 ^ 148))
def q11EdgeS000G020082E0AtanP3 : Rat := ((75680276269733658203648275503465922783451749125605752089 : Rat) / (1 * 2 ^ 222))
def q11EdgeS000G020082E0AtanP4 : Rat := ((320118135247281874732643461676931058103644592162526765956031839777780331681 : Rat) / (1 * 2 ^ 296))
def q11EdgeS000G020082E0AtanP5 : Rat := ((1354059810101135785676397005137397226624250751782606072406290939520041716335593390812696620649 : Rat) / (1 * 2 ^ 370))
def q11EdgeS000G020082E0AtanP6 : Rat := ((5727504216263211471439777761975232621048563390004726932606304996131561655873223725954715448951712279843327863921 : Rat) / (1 * 2 ^ 444))
theorem q11EdgeS000G020082E0AtanH6_exact : hsum (-q11EdgeS000G020082E0AtanDown ^ 2) 6 0 = q11EdgeS000G020082E0AtanH6 := by
  have hBridge1 : q11EdgeS000G020082E0AtanDown = N3.frac (2056666077) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2056666077 : Int) * (2056666077 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (4229875352282569929 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS000G020082E0AtanDown * q11EdgeS000G020082E0AtanDown) = N3.frac (4229875352282569929) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G020082E0AtanDown ^ 2) = (q11EdgeS000G020082E0AtanDown * q11EdgeS000G020082E0AtanDown) := pow_two q11EdgeS000G020082E0AtanDown
  have hBridge8 : (q11EdgeS000G020082E0AtanDown ^ 2) = N3.frac (4229875352282569929) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G020082E0AtanDown ^ 2)) = N3.frac (-4229875352282569929) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4229875352282569929) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G020082E0AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G020082E0AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G020082E0AtanH5_exact : hsum (-q11EdgeS000G020082E0AtanDown ^ 2) 5 1 = q11EdgeS000G020082E0AtanH5 := by
  have hBridge1 : q11EdgeS000G020082E0AtanDown = N3.frac (2056666077) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2056666077 : Int) * (2056666077 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (4229875352282569929 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS000G020082E0AtanDown * q11EdgeS000G020082E0AtanDown) = N3.frac (4229875352282569929) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G020082E0AtanDown ^ 2) = (q11EdgeS000G020082E0AtanDown * q11EdgeS000G020082E0AtanDown) := pow_two q11EdgeS000G020082E0AtanDown
  have hBridge8 : (q11EdgeS000G020082E0AtanDown ^ 2) = N3.frac (4229875352282569929) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G020082E0AtanDown ^ 2)) = N3.frac (-4229875352282569929) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4229875352282569929) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G020082E0AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G020082E0AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-4229875352282569929 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G020082E0AtanDown ^ 2)) * q11EdgeS000G020082E0AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G020082E0AtanDown ^ 2)) * q11EdgeS000G020082E0AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G020082E0AtanDown ^ 2)) * q11EdgeS000G020082E0AtanH6)) = q11EdgeS000G020082E0AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G020082E0AtanDown ^ 2) 5 0 q11EdgeS000G020082E0AtanH6 q11EdgeS000G020082E0AtanH5 q11EdgeS000G020082E0AtanH6_exact hBridge33
private theorem root158SharedFracBridge_65d7ff5ad729870d : q11EdgeS000G020082E0AtanH4 = N3.frac (207746056368093846273263) (((99 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS000G020082E0AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G020082E0AtanH4_exact : hsum (-q11EdgeS000G020082E0AtanDown ^ 2) 4 2 = q11EdgeS000G020082E0AtanH4 := by
  have hBridge1 : q11EdgeS000G020082E0AtanDown = N3.frac (2056666077) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2056666077 : Int) * (2056666077 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (4229875352282569929 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS000G020082E0AtanDown * q11EdgeS000G020082E0AtanDown) = N3.frac (4229875352282569929) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G020082E0AtanDown ^ 2) = (q11EdgeS000G020082E0AtanDown * q11EdgeS000G020082E0AtanDown) := pow_two q11EdgeS000G020082E0AtanDown
  have hBridge8 : (q11EdgeS000G020082E0AtanDown ^ 2) = N3.frac (4229875352282569929) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G020082E0AtanDown ^ 2)) = N3.frac (-4229875352282569929) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4229875352282569929) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G020082E0AtanH4 = N3.frac (207746056368093846273263) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_65d7ff5ad729870d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G020082E0AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-4229875352282569929 : Int) * (1 : Int) * (((11 * 2 ^ 74 : Nat) : Int) : Int) = (-4229875352282569929 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G020082E0AtanDown ^ 2)) * q11EdgeS000G020082E0AtanH5) = N3.frac (-4229875352282569929) (((11 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 74 : Nat) : Int) + (-4229875352282569929 : Int) * 9) * (((99 * 2 ^ 74 : Nat) : Int) : Int) = (207746056368093846273263 : Int) * 9 * ((11 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G020082E0AtanDown ^ 2)) * q11EdgeS000G020082E0AtanH5)) = N3.frac (207746056368093846273263) (((99 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (207746056368093846273263 : Int) * ((99 * 2 ^ 74 : Nat) : Int) = (207746056368093846273263 : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G020082E0AtanDown ^ 2)) * q11EdgeS000G020082E0AtanH5)) = q11EdgeS000G020082E0AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G020082E0AtanDown ^ 2) 4 1 q11EdgeS000G020082E0AtanH5 q11EdgeS000G020082E0AtanH4 q11EdgeS000G020082E0AtanH5_exact hBridge33
private theorem root158SharedFracBridge_5d04402a8b417fb6 : q11EdgeS000G020082E0AtanH3 = N3.frac (3924247690556549990786308104711195798176602295) (((77 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS000G020082E0AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G020082E0AtanH3_exact : hsum (-q11EdgeS000G020082E0AtanDown ^ 2) 3 3 = q11EdgeS000G020082E0AtanH3 := by
  have hBridge1 : q11EdgeS000G020082E0AtanDown = N3.frac (2056666077) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2056666077 : Int) * (2056666077 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (4229875352282569929 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS000G020082E0AtanDown * q11EdgeS000G020082E0AtanDown) = N3.frac (4229875352282569929) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G020082E0AtanDown ^ 2) = (q11EdgeS000G020082E0AtanDown * q11EdgeS000G020082E0AtanDown) := pow_two q11EdgeS000G020082E0AtanDown
  have hBridge8 : (q11EdgeS000G020082E0AtanDown ^ 2) = N3.frac (4229875352282569929) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G020082E0AtanDown ^ 2)) = N3.frac (-4229875352282569929) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4229875352282569929) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G020082E0AtanH3 = N3.frac (3924247690556549990786308104711195798176602295) (((77 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_5d04402a8b417fb6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G020082E0AtanH4 = N3.frac (207746056368093846273263) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_65d7ff5ad729870d
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-4229875352282569929 : Int) * (207746056368093846273263 : Int) * (((11 * 2 ^ 148 : Nat) : Int) : Int) = (-97637769262811731996901610702260982278703 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G020082E0AtanDown ^ 2)) * q11EdgeS000G020082E0AtanH4) = N3.frac (-97637769262811731996901610702260982278703) (((11 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 148 : Nat) : Int) + (-97637769262811731996901610702260982278703 : Int) * 7) * (((77 * 2 ^ 148 : Nat) : Int) : Int) = (3924247690556549990786308104711195798176602295 : Int) * 7 * ((11 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G020082E0AtanDown ^ 2)) * q11EdgeS000G020082E0AtanH4)) = N3.frac (3924247690556549990786308104711195798176602295) (((77 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (3924247690556549990786308104711195798176602295 : Int) * ((77 * 2 ^ 148 : Nat) : Int) = (3924247690556549990786308104711195798176602295 : Int) * ((77 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G020082E0AtanDown ^ 2)) * q11EdgeS000G020082E0AtanH4)) = q11EdgeS000G020082E0AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G020082E0AtanDown ^ 2) 3 2 q11EdgeS000G020082E0AtanH4 q11EdgeS000G020082E0AtanH3 q11EdgeS000G020082E0AtanH4_exact hBridge33
private theorem root158SharedFracBridge_6bc851b6c6e71733 : q11EdgeS000G020082E0AtanH2 = N3.frac (518895977949737131305542631374865004667912662415141405292844700362133) (((385 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS000G020082E0AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G020082E0AtanH2_exact : hsum (-q11EdgeS000G020082E0AtanDown ^ 2) 2 4 = q11EdgeS000G020082E0AtanH2 := by
  have hBridge1 : q11EdgeS000G020082E0AtanDown = N3.frac (2056666077) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2056666077 : Int) * (2056666077 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (4229875352282569929 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS000G020082E0AtanDown * q11EdgeS000G020082E0AtanDown) = N3.frac (4229875352282569929) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G020082E0AtanDown ^ 2) = (q11EdgeS000G020082E0AtanDown * q11EdgeS000G020082E0AtanDown) := pow_two q11EdgeS000G020082E0AtanDown
  have hBridge8 : (q11EdgeS000G020082E0AtanDown ^ 2) = N3.frac (4229875352282569929) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G020082E0AtanDown ^ 2)) = N3.frac (-4229875352282569929) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4229875352282569929) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G020082E0AtanH2 = N3.frac (518895977949737131305542631374865004667912662415141405292844700362133) (((385 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_6bc851b6c6e71733
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G020082E0AtanH3 = N3.frac (3924247690556549990786308104711195798176602295) (((77 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_5d04402a8b417fb6
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-4229875352282569929 : Int) * (3924247690556549990786308104711195798176602295 : Int) * (((77 * 2 ^ 222 : Nat) : Int) : Int) = (-16599078582536948359481810052577159920473543752922993679959387055 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((77 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G020082E0AtanDown ^ 2)) * q11EdgeS000G020082E0AtanH3) = N3.frac (-16599078582536948359481810052577159920473543752922993679959387055) (((77 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 222 : Nat) : Int) + (-16599078582536948359481810052577159920473543752922993679959387055 : Int) * 5) * (((385 * 2 ^ 222 : Nat) : Int) : Int) = (518895977949737131305542631374865004667912662415141405292844700362133 : Int) * 5 * ((77 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G020082E0AtanDown ^ 2)) * q11EdgeS000G020082E0AtanH3)) = N3.frac (518895977949737131305542631374865004667912662415141405292844700362133) (((385 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (518895977949737131305542631374865004667912662415141405292844700362133 : Int) * ((385 * 2 ^ 222 : Nat) : Int) = (518895977949737131305542631374865004667912662415141405292844700362133 : Int) * ((385 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G020082E0AtanDown ^ 2)) * q11EdgeS000G020082E0AtanH3)) = q11EdgeS000G020082E0AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G020082E0AtanDown ^ 2) 2 3 q11EdgeS000G020082E0AtanH3 q11EdgeS000G020082E0AtanH2 q11EdgeS000G020082E0AtanH3_exact hBridge33
private theorem root158SharedFracBridge_087198cfbee30809 : q11EdgeS000G020082E0AtanH1 = N3.frac (49009593584625986991875765941918063697658279510108214730417810481743467511949183981949703689) (((1155 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS000G020082E0AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G020082E0AtanH1_exact : hsum (-q11EdgeS000G020082E0AtanDown ^ 2) 1 5 = q11EdgeS000G020082E0AtanH1 := by
  have hBridge1 : q11EdgeS000G020082E0AtanDown = N3.frac (2056666077) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2056666077 : Int) * (2056666077 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (4229875352282569929 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS000G020082E0AtanDown * q11EdgeS000G020082E0AtanDown) = N3.frac (4229875352282569929) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G020082E0AtanDown ^ 2) = (q11EdgeS000G020082E0AtanDown * q11EdgeS000G020082E0AtanDown) := pow_two q11EdgeS000G020082E0AtanDown
  have hBridge8 : (q11EdgeS000G020082E0AtanDown ^ 2) = N3.frac (4229875352282569929) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G020082E0AtanDown ^ 2)) = N3.frac (-4229875352282569929) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4229875352282569929) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G020082E0AtanH1 = N3.frac (49009593584625986991875765941918063697658279510108214730417810481743467511949183981949703689) (((1155 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_087198cfbee30809
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G020082E0AtanH2 = N3.frac (518895977949737131305542631374865004667912662415141405292844700362133) (((385 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_6bc851b6c6e71733
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-4229875352282569929 : Int) * (518895977949737131305542631374865004667912662415141405292844700362133 : Int) * (((385 * 2 ^ 296 : Nat) : Int) : Int) = (-2194865307528152986236145144199434214226237492792100171439693615444171202035170196098557 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((385 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G020082E0AtanDown ^ 2)) * q11EdgeS000G020082E0AtanH2) = N3.frac (-2194865307528152986236145144199434214226237492792100171439693615444171202035170196098557) (((385 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 296 : Nat) : Int) + (-2194865307528152986236145144199434214226237492792100171439693615444171202035170196098557 : Int) * 3) * (((1155 * 2 ^ 296 : Nat) : Int) : Int) = (49009593584625986991875765941918063697658279510108214730417810481743467511949183981949703689 : Int) * 3 * ((385 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G020082E0AtanDown ^ 2)) * q11EdgeS000G020082E0AtanH2)) = N3.frac (49009593584625986991875765941918063697658279510108214730417810481743467511949183981949703689) (((1155 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (49009593584625986991875765941918063697658279510108214730417810481743467511949183981949703689 : Int) * ((1155 * 2 ^ 296 : Nat) : Int) = (49009593584625986991875765941918063697658279510108214730417810481743467511949183981949703689 : Int) * ((1155 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G020082E0AtanDown ^ 2)) * q11EdgeS000G020082E0AtanH2)) = q11EdgeS000G020082E0AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G020082E0AtanDown ^ 2) 1 4 q11EdgeS000G020082E0AtanH2 q11EdgeS000G020082E0AtanH1 q11EdgeS000G020082E0AtanH2_exact hBridge33
private theorem root158SharedFracBridge_555ff13f07b74454 : q11EdgeS000G020082E0AtanH0 = N3.frac (925820326342113013287850452295814999825923315034282226444359608932112344443161909975724417272508816137116387682213) (((385 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS000G020082E0AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G020082E0AtanH0_exact : hsum (-q11EdgeS000G020082E0AtanDown ^ 2) 0 6 = q11EdgeS000G020082E0AtanH0 := by
  have hBridge1 : q11EdgeS000G020082E0AtanDown = N3.frac (2056666077) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2056666077 : Int) * (2056666077 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (4229875352282569929 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS000G020082E0AtanDown * q11EdgeS000G020082E0AtanDown) = N3.frac (4229875352282569929) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G020082E0AtanDown ^ 2) = (q11EdgeS000G020082E0AtanDown * q11EdgeS000G020082E0AtanDown) := pow_two q11EdgeS000G020082E0AtanDown
  have hBridge8 : (q11EdgeS000G020082E0AtanDown ^ 2) = N3.frac (4229875352282569929) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G020082E0AtanDown ^ 2)) = N3.frac (-4229875352282569929) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4229875352282569929) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G020082E0AtanH0 = N3.frac (925820326342113013287850452295814999825923315034282226444359608932112344443161909975724417272508816137116387682213) (((385 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_555ff13f07b74454
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G020082E0AtanH1 = N3.frac (49009593584625986991875765941918063697658279510108214730417810481743467511949183981949703689) (((1155 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_087198cfbee30809
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-4229875352282569929 : Int) * (49009593584625986991875765941918063697658279510108214730417810481743467511949183981949703689 : Int) * (((385 * 2 ^ 370 : Nat) : Int) : Int) = (-69101490642998475298378182413229846665773047333799383282783684745741618021322775404275850702397346193657256027 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((1155 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G020082E0AtanDown ^ 2)) * q11EdgeS000G020082E0AtanH1) = N3.frac (-69101490642998475298378182413229846665773047333799383282783684745741618021322775404275850702397346193657256027) (((385 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 370 : Nat) : Int) + (-69101490642998475298378182413229846665773047333799383282783684745741618021322775404275850702397346193657256027 : Int) * 1) * (((385 * 2 ^ 370 : Nat) : Int) : Int) = (925820326342113013287850452295814999825923315034282226444359608932112344443161909975724417272508816137116387682213 : Int) * 1 * ((385 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G020082E0AtanDown ^ 2)) * q11EdgeS000G020082E0AtanH1)) = N3.frac (925820326342113013287850452295814999825923315034282226444359608932112344443161909975724417272508816137116387682213) (((385 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (925820326342113013287850452295814999825923315034282226444359608932112344443161909975724417272508816137116387682213 : Int) * ((385 * 2 ^ 370 : Nat) : Int) = (925820326342113013287850452295814999825923315034282226444359608932112344443161909975724417272508816137116387682213 : Int) * ((385 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G020082E0AtanDown ^ 2)) * q11EdgeS000G020082E0AtanH1)) = q11EdgeS000G020082E0AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G020082E0AtanDown ^ 2) 0 5 q11EdgeS000G020082E0AtanH1 q11EdgeS000G020082E0AtanH0 q11EdgeS000G020082E0AtanH1_exact hBridge33
theorem q11EdgeS000G020082E0AtanP0_exact : (q11EdgeS000G020082E0AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G020082E0AtanP0 := by
  have hBridge1 : q11EdgeS000G020082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G020082E0AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_e86e50039f3e49c0 : q11EdgeS000G020082E0AtanP1 = N3.frac (4229875352282569929) (((1 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS000G020082E0AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G020082E0AtanP1_exact : (q11EdgeS000G020082E0AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G020082E0AtanP1 := by
  have hBridge1 : q11EdgeS000G020082E0AtanP1 = N3.frac (4229875352282569929) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_e86e50039f3e49c0
  have hBridge2 : q11EdgeS000G020082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G020082E0AtanDown = N3.frac (2056666077) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2056666077 : Int) * (2056666077 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (4229875352282569929 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS000G020082E0AtanDown * q11EdgeS000G020082E0AtanDown) = N3.frac (4229875352282569929) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G020082E0AtanDown ^ 2) = (q11EdgeS000G020082E0AtanDown * q11EdgeS000G020082E0AtanDown) := pow_two q11EdgeS000G020082E0AtanDown
  have hBridge10 : (q11EdgeS000G020082E0AtanDown ^ 2) = N3.frac (4229875352282569929) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (4229875352282569929 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (4229875352282569929 : Int) * 1 * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G020082E0AtanP0 * (q11EdgeS000G020082E0AtanDown ^ 2)) = N3.frac (4229875352282569929) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4229875352282569929 : Int) * ((1 * 2 ^ 74 : Nat) : Int) = (4229875352282569929 : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G020082E0AtanP0 * (q11EdgeS000G020082E0AtanDown ^ 2)) = q11EdgeS000G020082E0AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G020082E0AtanDown ^ 2) 0 q11EdgeS000G020082E0AtanP0 q11EdgeS000G020082E0AtanP1 q11EdgeS000G020082E0AtanP0_exact hBridge19
private theorem root158SharedFracBridge_9f1d3a3538ec936a : q11EdgeS000G020082E0AtanP2 = N3.frac (17891845495847595059866825780775065041) (((1 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS000G020082E0AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G020082E0AtanP2_exact : (q11EdgeS000G020082E0AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G020082E0AtanP2 := by
  have hBridge1 : q11EdgeS000G020082E0AtanP2 = N3.frac (17891845495847595059866825780775065041) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_9f1d3a3538ec936a
  have hBridge2 : q11EdgeS000G020082E0AtanP1 = N3.frac (4229875352282569929) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_e86e50039f3e49c0
  have hBridge3 : q11EdgeS000G020082E0AtanDown = N3.frac (2056666077) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2056666077 : Int) * (2056666077 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (4229875352282569929 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS000G020082E0AtanDown * q11EdgeS000G020082E0AtanDown) = N3.frac (4229875352282569929) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G020082E0AtanDown ^ 2) = (q11EdgeS000G020082E0AtanDown * q11EdgeS000G020082E0AtanDown) := pow_two q11EdgeS000G020082E0AtanDown
  have hBridge10 : (q11EdgeS000G020082E0AtanDown ^ 2) = N3.frac (4229875352282569929) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4229875352282569929 : Int) * (4229875352282569929 : Int) * (((1 * 2 ^ 148 : Nat) : Int) : Int) = (17891845495847595059866825780775065041 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G020082E0AtanP1 * (q11EdgeS000G020082E0AtanDown ^ 2)) = N3.frac (17891845495847595059866825780775065041) (((1 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (17891845495847595059866825780775065041 : Int) * ((1 * 2 ^ 148 : Nat) : Int) = (17891845495847595059866825780775065041 : Int) * ((1 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G020082E0AtanP1 * (q11EdgeS000G020082E0AtanDown ^ 2)) = q11EdgeS000G020082E0AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G020082E0AtanDown ^ 2) 1 q11EdgeS000G020082E0AtanP1 q11EdgeS000G020082E0AtanP2 q11EdgeS000G020082E0AtanP1_exact hBridge19
private theorem root158SharedFracBridge_f85140511a9ebdaa : q11EdgeS000G020082E0AtanP3 = N3.frac (75680276269733658203648275503465922783451749125605752089) (((1 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS000G020082E0AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G020082E0AtanP3_exact : (q11EdgeS000G020082E0AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G020082E0AtanP3 := by
  have hBridge1 : q11EdgeS000G020082E0AtanP3 = N3.frac (75680276269733658203648275503465922783451749125605752089) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_f85140511a9ebdaa
  have hBridge2 : q11EdgeS000G020082E0AtanP2 = N3.frac (17891845495847595059866825780775065041) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_9f1d3a3538ec936a
  have hBridge3 : q11EdgeS000G020082E0AtanDown = N3.frac (2056666077) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2056666077 : Int) * (2056666077 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (4229875352282569929 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS000G020082E0AtanDown * q11EdgeS000G020082E0AtanDown) = N3.frac (4229875352282569929) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G020082E0AtanDown ^ 2) = (q11EdgeS000G020082E0AtanDown * q11EdgeS000G020082E0AtanDown) := pow_two q11EdgeS000G020082E0AtanDown
  have hBridge10 : (q11EdgeS000G020082E0AtanDown ^ 2) = N3.frac (4229875352282569929) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (17891845495847595059866825780775065041 : Int) * (4229875352282569929 : Int) * (((1 * 2 ^ 222 : Nat) : Int) : Int) = (75680276269733658203648275503465922783451749125605752089 : Int) * ((1 * 2 ^ 148 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G020082E0AtanP2 * (q11EdgeS000G020082E0AtanDown ^ 2)) = N3.frac (75680276269733658203648275503465922783451749125605752089) (((1 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (75680276269733658203648275503465922783451749125605752089 : Int) * ((1 * 2 ^ 222 : Nat) : Int) = (75680276269733658203648275503465922783451749125605752089 : Int) * ((1 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G020082E0AtanP2 * (q11EdgeS000G020082E0AtanDown ^ 2)) = q11EdgeS000G020082E0AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G020082E0AtanDown ^ 2) 2 q11EdgeS000G020082E0AtanP2 q11EdgeS000G020082E0AtanP3 q11EdgeS000G020082E0AtanP2_exact hBridge19
private theorem root158SharedFracBridge_dd3c23642e3c80bf : q11EdgeS000G020082E0AtanP4 = N3.frac (320118135247281874732643461676931058103644592162526765956031839777780331681) (((1 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS000G020082E0AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G020082E0AtanP4_exact : (q11EdgeS000G020082E0AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G020082E0AtanP4 := by
  have hBridge1 : q11EdgeS000G020082E0AtanP4 = N3.frac (320118135247281874732643461676931058103644592162526765956031839777780331681) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_dd3c23642e3c80bf
  have hBridge2 : q11EdgeS000G020082E0AtanP3 = N3.frac (75680276269733658203648275503465922783451749125605752089) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_f85140511a9ebdaa
  have hBridge3 : q11EdgeS000G020082E0AtanDown = N3.frac (2056666077) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2056666077 : Int) * (2056666077 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (4229875352282569929 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS000G020082E0AtanDown * q11EdgeS000G020082E0AtanDown) = N3.frac (4229875352282569929) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G020082E0AtanDown ^ 2) = (q11EdgeS000G020082E0AtanDown * q11EdgeS000G020082E0AtanDown) := pow_two q11EdgeS000G020082E0AtanDown
  have hBridge10 : (q11EdgeS000G020082E0AtanDown ^ 2) = N3.frac (4229875352282569929) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (75680276269733658203648275503465922783451749125605752089 : Int) * (4229875352282569929 : Int) * (((1 * 2 ^ 296 : Nat) : Int) : Int) = (320118135247281874732643461676931058103644592162526765956031839777780331681 : Int) * ((1 * 2 ^ 222 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G020082E0AtanP3 * (q11EdgeS000G020082E0AtanDown ^ 2)) = N3.frac (320118135247281874732643461676931058103644592162526765956031839777780331681) (((1 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (320118135247281874732643461676931058103644592162526765956031839777780331681 : Int) * ((1 * 2 ^ 296 : Nat) : Int) = (320118135247281874732643461676931058103644592162526765956031839777780331681 : Int) * ((1 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G020082E0AtanP3 * (q11EdgeS000G020082E0AtanDown ^ 2)) = q11EdgeS000G020082E0AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G020082E0AtanDown ^ 2) 3 q11EdgeS000G020082E0AtanP3 q11EdgeS000G020082E0AtanP4 q11EdgeS000G020082E0AtanP3_exact hBridge19
private theorem root158SharedFracBridge_b8229a3151fd8340 : q11EdgeS000G020082E0AtanP5 = N3.frac (1354059810101135785676397005137397226624250751782606072406290939520041716335593390812696620649) (((1 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS000G020082E0AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G020082E0AtanP5_exact : (q11EdgeS000G020082E0AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G020082E0AtanP5 := by
  have hBridge1 : q11EdgeS000G020082E0AtanP5 = N3.frac (1354059810101135785676397005137397226624250751782606072406290939520041716335593390812696620649) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_b8229a3151fd8340
  have hBridge2 : q11EdgeS000G020082E0AtanP4 = N3.frac (320118135247281874732643461676931058103644592162526765956031839777780331681) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_dd3c23642e3c80bf
  have hBridge3 : q11EdgeS000G020082E0AtanDown = N3.frac (2056666077) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2056666077 : Int) * (2056666077 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (4229875352282569929 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS000G020082E0AtanDown * q11EdgeS000G020082E0AtanDown) = N3.frac (4229875352282569929) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G020082E0AtanDown ^ 2) = (q11EdgeS000G020082E0AtanDown * q11EdgeS000G020082E0AtanDown) := pow_two q11EdgeS000G020082E0AtanDown
  have hBridge10 : (q11EdgeS000G020082E0AtanDown ^ 2) = N3.frac (4229875352282569929) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (320118135247281874732643461676931058103644592162526765956031839777780331681 : Int) * (4229875352282569929 : Int) * (((1 * 2 ^ 370 : Nat) : Int) : Int) = (1354059810101135785676397005137397226624250751782606072406290939520041716335593390812696620649 : Int) * ((1 * 2 ^ 296 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G020082E0AtanP4 * (q11EdgeS000G020082E0AtanDown ^ 2)) = N3.frac (1354059810101135785676397005137397226624250751782606072406290939520041716335593390812696620649) (((1 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1354059810101135785676397005137397226624250751782606072406290939520041716335593390812696620649 : Int) * ((1 * 2 ^ 370 : Nat) : Int) = (1354059810101135785676397005137397226624250751782606072406290939520041716335593390812696620649 : Int) * ((1 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G020082E0AtanP4 * (q11EdgeS000G020082E0AtanDown ^ 2)) = q11EdgeS000G020082E0AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G020082E0AtanDown ^ 2) 4 q11EdgeS000G020082E0AtanP4 q11EdgeS000G020082E0AtanP5 q11EdgeS000G020082E0AtanP4_exact hBridge19
private theorem root158SharedFracBridge_e60c5f60b303c262 : q11EdgeS000G020082E0AtanP6 = N3.frac (5727504216263211471439777761975232621048563390004726932606304996131561655873223725954715448951712279843327863921) (((1 * 2 ^ 444 : Nat) : Int)) := by simp only [q11EdgeS000G020082E0AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G020082E0AtanP6_exact : (q11EdgeS000G020082E0AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G020082E0AtanP6 := by
  have hBridge1 : q11EdgeS000G020082E0AtanP6 = N3.frac (5727504216263211471439777761975232621048563390004726932606304996131561655873223725954715448951712279843327863921) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_e60c5f60b303c262
  have hBridge2 : q11EdgeS000G020082E0AtanP5 = N3.frac (1354059810101135785676397005137397226624250751782606072406290939520041716335593390812696620649) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_b8229a3151fd8340
  have hBridge3 : q11EdgeS000G020082E0AtanDown = N3.frac (2056666077) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2056666077 : Int) * (2056666077 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (4229875352282569929 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS000G020082E0AtanDown * q11EdgeS000G020082E0AtanDown) = N3.frac (4229875352282569929) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G020082E0AtanDown ^ 2) = (q11EdgeS000G020082E0AtanDown * q11EdgeS000G020082E0AtanDown) := pow_two q11EdgeS000G020082E0AtanDown
  have hBridge10 : (q11EdgeS000G020082E0AtanDown ^ 2) = N3.frac (4229875352282569929) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1354059810101135785676397005137397226624250751782606072406290939520041716335593390812696620649 : Int) * (4229875352282569929 : Int) * (((1 * 2 ^ 444 : Nat) : Int) : Int) = (5727504216263211471439777761975232621048563390004726932606304996131561655873223725954715448951712279843327863921 : Int) * ((1 * 2 ^ 370 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G020082E0AtanP5 * (q11EdgeS000G020082E0AtanDown ^ 2)) = N3.frac (5727504216263211471439777761975232621048563390004726932606304996131561655873223725954715448951712279843327863921) (((1 * 2 ^ 444 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5727504216263211471439777761975232621048563390004726932606304996131561655873223725954715448951712279843327863921 : Int) * ((1 * 2 ^ 444 : Nat) : Int) = (5727504216263211471439777761975232621048563390004726932606304996131561655873223725954715448951712279843327863921 : Int) * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G020082E0AtanP5 * (q11EdgeS000G020082E0AtanDown ^ 2)) = q11EdgeS000G020082E0AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G020082E0AtanDown ^ 2) 5 q11EdgeS000G020082E0AtanP5 q11EdgeS000G020082E0AtanP6 q11EdgeS000G020082E0AtanP5_exact hBridge19
def q11EdgeS000G020082E0AtanSeries : QI := ⟨((467577417229737011742346036050305383317304278535557571061967777980391849720798736960530658343431285200710883177947058316086959896993878541792936947 : Rat) / (5005 * 2 ^ 481)), ((467577417258157541547820047620543574048602099168728910379381326741767537606116946407217226067037287130564126854874637647461881184633339311825910797 : Rat) / (5005 * 2 ^ 481))⟩
def q11EdgeS000G020082E0AtanShifted : QI := ⟨((467577417229737011742346036050305383317304278535557571061967777980391849720798736960530658343431285200710883177947058316086959896993878541792936947 : Rat) / (5005 * 2 ^ 481)), ((467577417258157541547820047620543574048602099168728910379381326741767537606116946407217226067037287130564126854874637647461881184633339311825910797 : Rat) / (5005 * 2 ^ 481))⟩
def q11EdgeS000G020082E0AtanPositive : QI := ⟨((927310380066652680355289400356770253085160975036457460261238470385000987529117159492487131225937789503751690529858162812145179898064814576925105420566621604484071 : Rat) / (95462799072265625 * 2 ^ 481)), ((927310380067194758944952286528369709908737840461268238171854980505426354769752440392983355119132660857222961360685024241129330959890869383557150117999108685622297 : Rat) / (95462799072265625 * 2 ^ 481))⟩
def q11EdgeS000G020082E0AtanValue : QI := ⟨((1710656725515 : Rat) / 1099511627776), ((1710656725517 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_a4d63d65e6fe89fd : q11EdgeS000G020082E0AtanSeries.lo = N3.frac (467577417229737011742346036050305383317304278535557571061967777980391849720798736960530658343431285200710883177947058316086959896993878541792936947) (((5005 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS000G020082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_4ec2f9a405935330 : q11EdgeS000G020082E0AtanSeries.hi = N3.frac (467577417258157541547820047620543574048602099168728910379381326741767537606116946407217226067037287130564126854874637647461881184633339311825910797) (((5005 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS000G020082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G020082E0AtanSeries_exact : atser q11EdgeS000G020082E0AtanRatio = q11EdgeS000G020082E0AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G020082E0AtanRatio q11EdgeS000G020082E0AtanDown q11EdgeS000G020082E0AtanUp q11EdgeS000G020082E0AtanH0 q11EdgeS000G020082E0AtanP6 q11EdgeS000G020082E0AtanSeries
    q11EdgeS000G020082E0AtanDown_exact q11EdgeS000G020082E0AtanUp_exact q11EdgeS000G020082E0AtanH0_exact q11EdgeS000G020082E0AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G020082E0AtanDown = N3.frac (2056666077) (137438953472) := rfl
  have hBridge5 : q11EdgeS000G020082E0AtanUp = N3.frac (16453328617) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G020082E0AtanH0 = N3.frac (925820326342113013287850452295814999825923315034282226444359608932112344443161909975724417272508816137116387682213) (((385 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_555ff13f07b74454
  have hBridge7 : q11EdgeS000G020082E0AtanP6 = N3.frac (5727504216263211471439777761975232621048563390004726932606304996131561655873223725954715448951712279843327863921) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_e60c5f60b303c262
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt10 : (0 : Int) * 137438953472 ≤ (2056666077 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2056666077 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G020082E0AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (2056666077 : Int) * (925820326342113013287850452295814999825923315034282226444359608932112344443161909975724417272508816137116387682213 : Int) * (((385 * 2 ^ 407 : Nat) : Int) : Int) = (1904103258584893330929372261485909479209737387234392347172146735679661654769190554865600302504961746832637455146788133388401 : Int) * 137438953472 * ((385 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G020082E0AtanDown * q11EdgeS000G020082E0AtanH0) = N3.frac (1904103258584893330929372261485909479209737387234392347172146735679661654769190554865600302504961746832637455146788133388401) (((385 * 2 ^ 407 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (2056666077 : Int) * (5727504216263211471439777761975232621048563390004726932606304996131561655873223725954715448951712279843327863921 : Int) * (((1 * 2 ^ 481 : Nat) : Int) : Int) = (11779563627463018736387445271473441445894376493806842751939652681859399086668407049802607702046811857018103292515192907917 : Int) * 137438953472 * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G020082E0AtanDown * q11EdgeS000G020082E0AtanP6) = N3.frac (11779563627463018736387445271473441445894376493806842751939652681859399086668407049802607702046811857018103292515192907917) (((1 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11779563627463018736387445271473441445894376493806842751939652681859399086668407049802607702046811857018103292515192907917 : Int) * 1 * (((13 * 2 ^ 481 : Nat) : Int) : Int) = (11779563627463018736387445271473441445894376493806842751939652681859399086668407049802607702046811857018103292515192907917 : Int) * ((1 * 2 ^ 481 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G020082E0AtanDown * q11EdgeS000G020082E0AtanP6) / (13 : Rat)) = N3.frac (11779563627463018736387445271473441445894376493806842751939652681859399086668407049802607702046811857018103292515192907917) (((13 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((1904103258584893330929372261485909479209737387234392347172146735679661654769190554865600302504961746832637455146788133388401 : Int) * ((13 * 2 ^ 481 : Nat) : Int) - (11779563627463018736387445271473441445894376493806842751939652681859399086668407049802607702046811857018103292515192907917 : Int) * ((385 * 2 ^ 407 : Nat) : Int)) * (((5005 * 2 ^ 481 : Nat) : Int) : Int) = (467577417229737011742346036050305383317304278535557571061967777980391849720798736960530658343431285200710883177947058316086959896993878541792936947 : Int) * ((385 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G020082E0AtanDown * q11EdgeS000G020082E0AtanH0) - ((q11EdgeS000G020082E0AtanDown * q11EdgeS000G020082E0AtanP6) / (13 : Rat))) = N3.frac (467577417229737011742346036050305383317304278535557571061967777980391849720798736960530658343431285200710883177947058316086959896993878541792936947) (((5005 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((1904103258584893330929372261485909479209737387234392347172146735679661654769190554865600302504961746832637455146788133388401 : Int) * ((13 * 2 ^ 481 : Nat) : Int) + (11779563627463018736387445271473441445894376493806842751939652681859399086668407049802607702046811857018103292515192907917 : Int) * ((385 * 2 ^ 407 : Nat) : Int)) * (((5005 * 2 ^ 481 : Nat) : Int) : Int) = (467577417229737011742355106314298529841731296868416605611881116650292080989717730493095690080728019874139231185877634361216863836529115240332033037 : Int) * ((385 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G020082E0AtanDown * q11EdgeS000G020082E0AtanH0) + ((q11EdgeS000G020082E0AtanDown * q11EdgeS000G020082E0AtanP6) / (13 : Rat))) = N3.frac (467577417229737011742355106314298529841731296868416605611881116650292080989717730493095690080728019874139231185877634361216863836529115240332033037) (((5005 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((16453328617 : Int) * 137438953472 - (2056666077 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge43 : (q11EdgeS000G020082E0AtanUp - q11EdgeS000G020082E0AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((467577417229737011742355106314298529841731296868416605611881116650292080989717730493095690080728019874139231185877634361216863836529115240332033037 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 481 : Nat) : Int)) * (((5005 * 2 ^ 481 : Nat) : Int) : Int) = (467577417258157541547820047620543574048602099168728910379381326741767537606116946407217226067037287130564126854874637647461881184633339311825910797 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G020082E0AtanDown * q11EdgeS000G020082E0AtanH0) + ((q11EdgeS000G020082E0AtanDown * q11EdgeS000G020082E0AtanP6) / (13 : Rat))) + (q11EdgeS000G020082E0AtanUp - q11EdgeS000G020082E0AtanDown)) = N3.frac (467577417258157541547820047620543574048602099168728910379381326741767537606116946407217226067037287130564126854874637647461881184633339311825910797) (((5005 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G020082E0AtanSeries.lo = N3.frac (467577417229737011742346036050305383317304278535557571061967777980391849720798736960530658343431285200710883177947058316086959896993878541792936947) (((5005 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_a4d63d65e6fe89fd
  have hBridge52 : q11EdgeS000G020082E0AtanSeries.hi = N3.frac (467577417258157541547820047620543574048602099168728910379381326741767537606116946407217226067037287130564126854874637647461881184633339311825910797) (((5005 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_4ec2f9a405935330
  have hInt53 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (467577417229737011742346036050305383317304278535557571061967777980391849720798736960530658343431285200710883177947058316086959896993878541792936947 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) = (467577417229737011742346036050305383317304278535557571061967777980391849720798736960530658343431285200710883177947058316086959896993878541792936947 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G020082E0AtanDown * q11EdgeS000G020082E0AtanH0) - ((q11EdgeS000G020082E0AtanDown * q11EdgeS000G020082E0AtanP6) / (13 : Rat))) = q11EdgeS000G020082E0AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (467577417258157541547820047620543574048602099168728910379381326741767537606116946407217226067037287130564126854874637647461881184633339311825910797 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) = (467577417258157541547820047620543574048602099168728910379381326741767537606116946407217226067037287130564126854874637647461881184633339311825910797 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G020082E0AtanDown * q11EdgeS000G020082E0AtanH0) + ((q11EdgeS000G020082E0AtanDown * q11EdgeS000G020082E0AtanP6) / (13 : Rat))) + (q11EdgeS000G020082E0AtanUp - q11EdgeS000G020082E0AtanDown)) = q11EdgeS000G020082E0AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_b754b2bc1842461b : q11EdgeS000G020082E0AtanShifted.lo = N3.frac (467577417229737011742346036050305383317304278535557571061967777980391849720798736960530658343431285200710883177947058316086959896993878541792936947) (((5005 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS000G020082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ad368e4941a7d884 : q11EdgeS000G020082E0AtanShifted.hi = N3.frac (467577417258157541547820047620543574048602099168728910379381326741767537606116946407217226067037287130564126854874637647461881184633339311825910797) (((5005 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS000G020082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G020082E0AtanShifted_exact : atanS q11EdgeS000G020082E0AtanReduced = q11EdgeS000G020082E0AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G020082E0AtanReduced q11EdgeS000G020082E0AtanRatio q11EdgeS000G020082E0AtanIndex q11EdgeS000G020082E0AtanSeries q11EdgeS000G020082E0AtanShifted
    q11EdgeS000G020082E0AtanIndex_exact q11EdgeS000G020082E0AtanRatio_exact q11EdgeS000G020082E0AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G020082E0AtanSeries.lo = N3.frac (467577417229737011742346036050305383317304278535557571061967777980391849720798736960530658343431285200710883177947058316086959896993878541792936947) (((5005 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_a4d63d65e6fe89fd
  have hBridge5 : q11EdgeS000G020082E0AtanSeries.hi = N3.frac (467577417258157541547820047620543574048602099168728910379381326741767537606116946407217226067037287130564126854874637647461881184633339311825910797) (((5005 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_4ec2f9a405935330
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) + (467577417229737011742346036050305383317304278535557571061967777980391849720798736960530658343431285200710883177947058316086959896993878541792936947 : Int) * 1) * (((5005 * 2 ^ 481 : Nat) : Int) : Int) = (467577417229737011742346036050305383317304278535557571061967777980391849720798736960530658343431285200710883177947058316086959896993878541792936947 : Int) * 1 * ((5005 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G020082E0AtanSeries.lo) = N3.frac (467577417229737011742346036050305383317304278535557571061967777980391849720798736960530658343431285200710883177947058316086959896993878541792936947) (((5005 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) + (467577417258157541547820047620543574048602099168728910379381326741767537606116946407217226067037287130564126854874637647461881184633339311825910797 : Int) * 1) * (((5005 * 2 ^ 481 : Nat) : Int) : Int) = (467577417258157541547820047620543574048602099168728910379381326741767537606116946407217226067037287130564126854874637647461881184633339311825910797 : Int) * 1 * ((5005 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G020082E0AtanSeries.hi) = N3.frac (467577417258157541547820047620543574048602099168728910379381326741767537606116946407217226067037287130564126854874637647461881184633339311825910797) (((5005 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G020082E0AtanShifted.lo = N3.frac (467577417229737011742346036050305383317304278535557571061967777980391849720798736960530658343431285200710883177947058316086959896993878541792936947) (((5005 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_b754b2bc1842461b
  have hBridge17 : q11EdgeS000G020082E0AtanShifted.hi = N3.frac (467577417258157541547820047620543574048602099168728910379381326741767537606116946407217226067037287130564126854874637647461881184633339311825910797) (((5005 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_ad368e4941a7d884
  have hInt18 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (467577417229737011742346036050305383317304278535557571061967777980391849720798736960530658343431285200710883177947058316086959896993878541792936947 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) = (467577417229737011742346036050305383317304278535557571061967777980391849720798736960530658343431285200710883177947058316086959896993878541792936947 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G020082E0AtanSeries.lo) = q11EdgeS000G020082E0AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (467577417258157541547820047620543574048602099168728910379381326741767537606116946407217226067037287130564126854874637647461881184633339311825910797 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) = (467577417258157541547820047620543574048602099168728910379381326741767537606116946407217226067037287130564126854874637647461881184633339311825910797 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G020082E0AtanSeries.hi) = q11EdgeS000G020082E0AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G020082E0AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_50bd0e40ad53e17a : q11EdgeS000G020082E0AtanPositive.lo = N3.frac (927310380066652680355289400356770253085160975036457460261238470385000987529117159492487131225937789503751690529858162812145179898064814576925105420566621604484071) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS000G020082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_94f1ada6481aebd8 : q11EdgeS000G020082E0AtanPositive.hi = N3.frac (927310380067194758944952286528369709908737840461268238171854980505426354769752440392983355119132660857222961360685024241129330959890869383557150117999108685622297) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS000G020082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G020082E0AtanPositive_exact : atanP q11EdgeS000G020082E0AtanMagnitude = q11EdgeS000G020082E0AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G020082E0AtanMagnitude q11EdgeS000G020082E0AtanReduced q11EdgeS000G020082E0AtanShifted q11EdgeS000G020082E0AtanPositive
    q11EdgeS000G020082E0AtanReduced_exact q11EdgeS000G020082E0AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G020082E0AtanMagnitude = N3.frac (12031814305476703188449) (180046658550000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (180046658550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 180046658549999999999 rfl
  have hInt7 : (1 : Int) * 180046658550000000000 < (12031814305476703188449 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11851767646926703188448 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G020082E0AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G020082E0AtanShifted.lo = N3.frac (467577417229737011742346036050305383317304278535557571061967777980391849720798736960530658343431285200710883177947058316086959896993878541792936947) (((5005 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_b754b2bc1842461b
  have hBridge24 : q11EdgeS000G020082E0AtanShifted.hi = N3.frac (467577417258157541547820047620543574048602099168728910379381326741767537606116946407217226067037287130564126854874637647461881184633339311825910797) (((5005 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_ad368e4941a7d884
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) - (467577417258157541547820047620543574048602099168728910379381326741767537606116946407217226067037287130564126854874637647461881184633339311825910797 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) = (927310380066652680355289400356770253085160975036457460261238470385000987529117159492487131225937789503751690529858162812145179898064814576925105420566621604484071 : Int) * 100000000000000000000 * ((5005 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G020082E0AtanShifted.hi) = N3.frac (927310380066652680355289400356770253085160975036457460261238470385000987529117159492487131225937789503751690529858162812145179898064814576925105420566621604484071) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) - (467577417229737011742346036050305383317304278535557571061967777980391849720798736960530658343431285200710883177947058316086959896993878541792936947 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) = (927310380067194758944952286528369709908737840461268238171854980505426354769752440392983355119132660857222961360685024241129330959890869383557150117999108685622297 : Int) * 200000000000000000000 * ((5005 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G020082E0AtanShifted.lo) = N3.frac (927310380067194758944952286528369709908737840461268238171854980505426354769752440392983355119132660857222961360685024241129330959890869383557150117999108685622297) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G020082E0AtanPositive.lo = N3.frac (927310380066652680355289400356770253085160975036457460261238470385000987529117159492487131225937789503751690529858162812145179898064814576925105420566621604484071) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_50bd0e40ad53e17a
  have hBridge46 : q11EdgeS000G020082E0AtanPositive.hi = N3.frac (927310380067194758944952286528369709908737840461268238171854980505426354769752440392983355119132660857222961360685024241129330959890869383557150117999108685622297) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_94f1ada6481aebd8
  have hInt47 : (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (927310380066652680355289400356770253085160975036457460261238470385000987529117159492487131225937789503751690529858162812145179898064814576925105420566621604484071 : Int) * ((95462799072265625 * 2 ^ 481 : Nat) : Int) = (927310380066652680355289400356770253085160975036457460261238470385000987529117159492487131225937789503751690529858162812145179898064814576925105420566621604484071 : Int) * ((95462799072265625 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G020082E0AtanShifted.hi) = q11EdgeS000G020082E0AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (927310380067194758944952286528369709908737840461268238171854980505426354769752440392983355119132660857222961360685024241129330959890869383557150117999108685622297 : Int) * ((95462799072265625 * 2 ^ 481 : Nat) : Int) = (927310380067194758944952286528369709908737840461268238171854980505426354769752440392983355119132660857222961360685024241129330959890869383557150117999108685622297 : Int) * ((95462799072265625 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G020082E0AtanShifted.lo) = q11EdgeS000G020082E0AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G020082E0AtanValue_exact : atanI q11EdgeS000G020082E0AtanArgument = q11EdgeS000G020082E0AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G020082E0AtanArgument q11EdgeS000G020082E0AtanMagnitude q11EdgeS000G020082E0AtanPositive q11EdgeS000G020082E0AtanValue
    q11EdgeS000G020082E0AtanMagnitude_exact q11EdgeS000G020082E0AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G020082E0AtanArgument = N3.frac (12031814305476703188449) (180046658550000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (180046658550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 180046658549999999999 rfl
  have hInt7 : (0 : Int) * 180046658550000000000 ≤ (12031814305476703188449 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12031814305476703188449 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G020082E0AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G020082E0AtanPositive.lo = N3.frac (927310380066652680355289400356770253085160975036457460261238470385000987529117159492487131225937789503751690529858162812145179898064814576925105420566621604484071) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_50bd0e40ad53e17a
  have hBridge10 : q11EdgeS000G020082E0AtanPositive.hi = N3.frac (927310380067194758944952286528369709908737840461268238171854980505426354769752440392983355119132660857222961360685024241129330959890869383557150117999108685622297) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_94f1ada6481aebd8
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1710656725515 : Int) * ((95462799072265625 * 2 ^ 481 : Nat) : Int) ≤ (927310380066652680355289400356770253085160975036457460261238470385000987529117159492487131225937789503751690529858162812145179898064814576925105420566621604484071 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 427894520961203339064965956645385248320532887874175725149159514218504567236325500909042955607137299070599136606816614651838955769727196569079188599329765873156096 rfl
  have hInt13 : (927310380066652680355289400356770253085160975036457460261238470385000987529117159492487131225937789503751690529858162812145179898064814576925105420566621604484071 : Int) * 1099511627776 < ((1710656725515 : Int)+1) * ((95462799072265625 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 168127188264700786837778112839889919536512617803550280788419853721443917290992573458561568846322528949684897750736491564275741430088090752316011400670234126843903 rfl
  have hBridge14 : (rdn q11EdgeS000G020082E0AtanPositive.lo) = N3.frac (1710656725515) 1099511627776 := root129_rdn_cert (1710656725515 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1710656725517 : Int)-1) * ((95462799072265625 * 2 ^ 481 : Nat) : Int) < (927310380067194758944952286528369709908737840461268238171854980505426354769752440392983355119132660857222961360685024241129330959890869383557150117999108685622297 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 427894524238057554791741520728539838352879539487232993420853466552039277948613645489475402183786730304105432056816868529568593978100294804867267045711621990121471 rfl
  have hInt17 : (927310380067194758944952286528369709908737840461268238171854980505426354769752440392983355119132660857222961360685024241129330959890869383557150117999108685622297 : Int) * 1099511627776 ≤ (1710656725517 : Int) * ((95462799072265625 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 168127184987846571111002548756735329504165966190493012516725901387909206578704428878129122269673097716178602300736237686546103221714992516527932954288378009878528 rfl
  have hBridge18 : (rup q11EdgeS000G020082E0AtanPositive.hi) = N3.frac (1710656725517) 1099511627776 := root129_rup_cert (1710656725517 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G020082E0AtanValue.lo = N3.frac (1710656725515) (1099511627776) := rfl
  have hBridge20 : q11EdgeS000G020082E0AtanValue.hi = N3.frac (1710656725517) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1710656725515 : Int) * 1099511627776 = (1710656725515 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G020082E0AtanPositive.lo) = q11EdgeS000G020082E0AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1710656725517 : Int) * 1099511627776 = (1710656725517 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G020082E0AtanPositive.hi) = q11EdgeS000G020082E0AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G020082E0 : EV := ⟨⟨((-261176236727 : Rat) / 1099511627776), ((-32647029559 : Rat) / 137438953472)⟩, ⟨((1930700945031 : Rat) / 2199023255552), ((965350472621 : Rat) / 1099511627776)⟩, ⟨((1710656725515 : Rat) / 1099511627776), ((1710656725517 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS000G020082E0AtU_exact : edge q11EdgeS000G020082E0U q11EdgeS000G020082Y = q11EdgeS000G020082E0 := by
  refine q11Edge082_exact q11EdgeS000G020082E0U q11EdgeS000G020082Y q11EdgeS000G020082E0LogArgument q11EdgeS000G020082E0AtanArgument q11EdgeS000G020082E0LogValue q11EdgeS000G020082E0AtanValue q11EdgeS000G020082E0
    q11EdgeS000G020082E0LogArgument_exact q11EdgeS000G020082E0AtanArgument_exact q11EdgeS000G020082E0LogValue_exact q11EdgeS000G020082E0AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G020082E0U = N3.frac (12031814305476703188449) (5001236315068554005000) := rfl
  have hBridge5 : q11EdgeS000G020082Y = N3.frac (36009331710000000) (1000247263013710801) := rfl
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
  have hInt17 : 0 < (5001236315068554005000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5001236315068554004999 rfl
  have hInt18 : (0 : Int) * 5001236315068554005000 ≤ (12031814305476703188449 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12031814305476703188449 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G020082E0U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1000247263013710801 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1000247263013710800 rfl
  have hInt22 : (0 : Int) * 1000247263013710801 ≤ (36009331710000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 36009331710000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G020082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G020082E0LogValue.lo = N3.frac (1930700945031) (1099511627776) := rfl
  have hBridge25 : q11EdgeS000G020082E0LogValue.hi = N3.frac (965350472621) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1930700945031 : Int) * (2199023255552 : Int) = (1930700945031 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G020082E0LogValue.lo) = N3.frac (1930700945031) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (965350472621 : Int) * (1099511627776 : Int) = (965350472621 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G020082E0LogValue.hi) = N3.frac (965350472621) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G020082E0AtanValue.lo = N3.frac (1710656725515) (1099511627776) := rfl
  have hBridge37 : q11EdgeS000G020082E0AtanValue.hi = N3.frac (1710656725517) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1930700945031 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-268322310521 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G020082E0LogValue.lo) - (1 : Rat)) = N3.frac (-268322310521) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5001236315068554005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (10997834963346939622136228085760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (12031814305476703188449 : Int) * (-268322310521 : Int) * (10997834963346939622136228085760000 : Int) = (-3228404214205129903862363358371929 : Int) * 5001236315068554005000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS000G020082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G020082E0LogValue.lo) - (1 : Rat))) = N3.frac (-3228404214205129903862363358371929) (10997834963346939622136228085760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1000247263013710801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8592058565114796579793928192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (36009331710000000 : Int) * (1710656725515 : Int) * (8592058565114796579793928192 : Int) = (481246917742281684223828125 : Int) * 1000247263013710801 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS000G020082Y * q11EdgeS000G020082E0AtanValue.lo) = N3.frac (481246917742281684223828125) (8592058565114796579793928192) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (10997834963346939622136228085760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8592058565114796579793928192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (10997834963346939622136228085760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-3228404214205129903862363358371929 : Int) * 8592058565114796579793928192 + (481246917742281684223828125 : Int) * 10997834963346939622136228085760000) * (10997834963346939622136228085760000 : Int) = (-2612408159495009348055863358371929 : Int) * 10997834963346939622136228085760000 * 8592058565114796579793928192 := rfl
  have hBridge57 : ((q11EdgeS000G020082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G020082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS000G020082Y * q11EdgeS000G020082E0AtanValue.lo)) = N3.frac (-2612408159495009348055863358371929) (10997834963346939622136228085760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((965350472621 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-134161155155 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G020082E0LogValue.hi) - (1 : Rat)) = N3.frac (-134161155155) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5001236315068554005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (1099783496334693962213622808576000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (12031814305476703188449 : Int) * (-134161155155 : Int) * (1099783496334693962213622808576000 : Int) = (-322840421166641708540677898560919 : Int) * 5001236315068554005000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS000G020082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G020082E0LogValue.hi) - (1 : Rat))) = N3.frac (-322840421166641708540677898560919) (1099783496334693962213622808576000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1000247263013710801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8592058565114796579793928192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (36009331710000000 : Int) * (1710656725517 : Int) * (8592058565114796579793928192 : Int) = (481246917742844330031796875 : Int) * 1000247263013710801 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS000G020082Y * q11EdgeS000G020082E0AtanValue.hi) = N3.frac (481246917742844330031796875) (8592058565114796579793928192) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1099783496334693962213622808576000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8592058565114796579793928192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1099783496334693962213622808576000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-322840421166641708540677898560919 : Int) * 8592058565114796579793928192 + (481246917742844330031796875 : Int) * 1099783496334693962213622808576000) * (1099783496334693962213622808576000 : Int) = (-261240815695557634296607898560919 : Int) * 1099783496334693962213622808576000 * 8592058565114796579793928192 := rfl
  have hBridge77 : ((q11EdgeS000G020082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G020082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS000G020082Y * q11EdgeS000G020082E0AtanValue.hi)) = N3.frac (-261240815695557634296607898560919) (1099783496334693962213622808576000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (10997834963346939622136228085760000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-261176236727 : Int) * 10997834963346939622136228085760000 ≤ (-2612408159495009348055863358371929 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9915712552788573824766125692420096 rfl
  have hInt80 : (-2612408159495009348055863358371929 : Int) * 1099511627776 < ((-261176236727 : Int)+1) * 10997834963346939622136228085760000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1082122410558365797370102393339903 rfl
  have hBridge81 : (rdn ((q11EdgeS000G020082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G020082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS000G020082Y * q11EdgeS000G020082E0AtanValue.lo))) = N3.frac (-261176236727) 1099511627776 := root129_rdn_cert (-261176236727 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1099783496334693962213622808576000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-261176236472 : Int)-1) * 1099783496334693962213622808576000 < (-261240815695557634296607898560919 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 860174891703401852737050803961855 rfl
  have hInt84 : (-261240815695557634296607898560919 : Int) * 1099511627776 ≤ (-261176236472 : Int) * 1099783496334693962213622808576000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 239608604631292109476572004614144 rfl
  have hBridge85 : (rup ((q11EdgeS000G020082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G020082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS000G020082Y * q11EdgeS000G020082E0AtanValue.hi))) = N3.frac (-261176236472) 1099511627776 := root129_rup_cert (-261176236472 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G020082E0.g.lo = N3.frac (-261176236727) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-261176236727 : Int) * 1099511627776 = (-261176236727 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G020082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G020082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS000G020082Y * q11EdgeS000G020082E0AtanValue.lo))) = q11EdgeS000G020082E0.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G020082E0.g.hi = N3.frac (-32647029559) (137438953472) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-261176236472 : Int) * 137438953472 = (-32647029559 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G020082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G020082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS000G020082Y * q11EdgeS000G020082E0AtanValue.hi))) = q11EdgeS000G020082E0.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G020082E0.l.lo = N3.frac (1930700945031) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1930700945031 : Int) * 2199023255552 = (1930700945031 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G020082E0LogValue.lo) = q11EdgeS000G020082E0.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G020082E0.l.hi = N3.frac (965350472621) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (965350472621 : Int) * 1099511627776 = (965350472621 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G020082E0LogValue.hi) = q11EdgeS000G020082E0.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G020082E0.a.lo = N3.frac (1710656725515) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1710656725515 : Int) * 1099511627776 = (1710656725515 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS000G020082E0AtanValue.lo = q11EdgeS000G020082E0.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G020082E0.a.hi = N3.frac (1710656725517) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1710656725517 : Int) * 1099511627776 = (1710656725517 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS000G020082E0AtanValue.hi = q11EdgeS000G020082E0.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G020082E0_exact : edge (q11EdgeS000G020082X) q11EdgeS000G020082Y = q11EdgeS000G020082E0 := by
  rw [q11EdgeS000G020082E0U_exact]
  exact q11EdgeS000G020082E0AtU_exact

end Li2Lean.P0.Q11Data
end
