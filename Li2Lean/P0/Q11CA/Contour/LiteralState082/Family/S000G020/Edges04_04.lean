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
def q11EdgeS000G020082P04U : Rat := ((8280887069175287684699 : Rat) / 5001236315068554005000)
def q11EdgeS000G020082P04LogArgument : Rat := ((68605507451689506092291022286869136038720601 : Rat) / 25012364679160488783694082801601540025000000)
def q11EdgeS000G020082P04AtanArgument : Rat := ((8280887069175287684699 : Rat) / 180046658550000000000)
theorem q11EdgeS000G020082P04U_exact : q11EdgeS000G020082X - pinnedEdge 4 = q11EdgeS000G020082P04U := by
  have hBridge1 : q11EdgeS000G020082X = N3.frac (12031814305476703188449) (5001236315068554005000) := rfl
  have hBridge2 : pinnedEdge 4 = N3.frac (24) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5001236315068554005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5001236315068554005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12031814305476703188449 : Int) * 32 - (24 : Int) * 5001236315068554005000) * (5001236315068554005000 : Int) = (8280887069175287684699 : Int) * 5001236315068554005000 * 32 := rfl
  have hBridge7 : (q11EdgeS000G020082X - pinnedEdge 4) = N3.frac (8280887069175287684699) (5001236315068554005000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G020082P04U = N3.frac (8280887069175287684699) (5001236315068554005000) := rfl
  have hInt9 : (5001236315068554005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5001236315068554005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (8280887069175287684699 : Int) * 5001236315068554005000 = (8280887069175287684699 : Int) * 5001236315068554005000 := rfl
  have hBridge12 : (q11EdgeS000G020082X - pinnedEdge 4) = q11EdgeS000G020082P04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G020082P04LogArgument_exact : q11EdgeS000G020082P04U ^ 2 + q11EdgeS000G020082Y ^ 2 = q11EdgeS000G020082P04LogArgument := by
  have hBridge1 : q11EdgeS000G020082P04U = N3.frac (8280887069175287684699) (5001236315068554005000) := rfl
  have hInt2 : (5001236315068554005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5001236315068554005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25012364679160488783694082801601540025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8280887069175287684699 : Int) * (8280887069175287684699 : Int) * (25012364679160488783694082801601540025000000 : Int) = (68573090652434485804188522286869136038720601 : Int) * 5001236315068554005000 * 5001236315068554005000 := rfl
  have hBridge6 : (q11EdgeS000G020082P04U * q11EdgeS000G020082P04U) = N3.frac (68573090652434485804188522286869136038720601) (25012364679160488783694082801601540025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G020082P04U ^ 2) = (q11EdgeS000G020082P04U * q11EdgeS000G020082P04U) := pow_two q11EdgeS000G020082P04U
  have hBridge8 : (q11EdgeS000G020082P04U ^ 2) = N3.frac (68573090652434485804188522286869136038720601) (25012364679160488783694082801601540025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((68573090652434485804188522286869136038720601 : Int) * 1000494587166419551347763312064061601 + (1296671970200811524100000000000000 : Int) * 25012364679160488783694082801601540025000000) * (25012364679160488783694082801601540025000000 : Int) = (68605507451689506092291022286869136038720601 : Int) * 25012364679160488783694082801601540025000000 * 1000494587166419551347763312064061601 := rfl
  have hBridge21 : ((q11EdgeS000G020082P04U ^ 2) + (q11EdgeS000G020082Y ^ 2)) = N3.frac (68605507451689506092291022286869136038720601) (25012364679160488783694082801601540025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G020082P04LogArgument = N3.frac (68605507451689506092291022286869136038720601) (25012364679160488783694082801601540025000000) := rfl
  have hInt23 : (25012364679160488783694082801601540025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25012364679160488783694082801601540025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (68605507451689506092291022286869136038720601 : Int) * 25012364679160488783694082801601540025000000 = (68605507451689506092291022286869136038720601 : Int) * 25012364679160488783694082801601540025000000 := rfl
  have hBridge26 : ((q11EdgeS000G020082P04U ^ 2) + (q11EdgeS000G020082Y ^ 2)) = q11EdgeS000G020082P04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G020082P04AtanArgument_exact : q11EdgeS000G020082P04U / q11EdgeS000G020082Y = q11EdgeS000G020082P04AtanArgument := by
  have hBridge1 : q11EdgeS000G020082P04U = N3.frac (8280887069175287684699) (5001236315068554005000) := rfl
  have hBridge2 : q11EdgeS000G020082Y = N3.frac (36009331710000000) (1000247263013710801) := rfl
  have hInt3 : (5001236315068554005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1000247263013710801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (180046658550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (36009331710000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8280887069175287684699 : Int) * 1000247263013710801 * (180046658550000000000 : Int) = (8280887069175287684699 : Int) * 5001236315068554005000 * (36009331710000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G020082P04U / q11EdgeS000G020082Y) = N3.frac (8280887069175287684699) (180046658550000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G020082P04AtanArgument = N3.frac (8280887069175287684699) (180046658550000000000) := rfl
  have hInt10 : (180046658550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (180046658550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (8280887069175287684699 : Int) * 180046658550000000000 = (8280887069175287684699 : Int) * 180046658550000000000 := rfl
  have hBridge13 : (q11EdgeS000G020082P04U / q11EdgeS000G020082Y) = q11EdgeS000G020082P04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G020082P04LogK : Int := 2
def q11EdgeS000G020082P04LogDown : Rat := ((753952636427 : Rat) / 1099511627776)
def q11EdgeS000G020082P04LogUp : Rat := ((188488159107 : Rat) / 274877906944)
def q11EdgeS000G020082P04LogY : Rat := ((-345558991349 : Rat) / 1853464264203)
theorem q11EdgeS000G020082P04LogK_exact : logRed q11EdgeS000G020082P04LogArgument = q11EdgeS000G020082P04LogK := by
  have hBridge1 : q11EdgeS000G020082P04LogArgument = N3.frac (68605507451689506092291022286869136038720601) (25012364679160488783694082801601540025000000) := rfl
  have hInt2 : (25012364679160488783694082801601540025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-1318386893872541358378890507093663190360599 : Int) * 68605507451689506092291022286869136038720601 + (3616155570734235007300753320755820200348952 : Int) * 25012364679160488783694082801601540025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G020082P04LogArgument.num = (68605507451689506092291022286869136038720601 : Int) ∧ q11EdgeS000G020082P04LogArgument.den = (25012364679160488783694082801601540025000000 : Nat) := N3.canonical hInt2 (-1318386893872541358378890507093663190360599) (3616155570734235007300753320755820200348952) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 145 ≤ 68605507451689506092291022286869136038720601 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (68605507451689506092291022286869136038720601 : Nat) < 2 ^ (145 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 68605507451689506092291022286869136038720601 = 145 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25012364679160488783694082801601540025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25012364679160488783694082801601540025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25012364679160488783694082801601540025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (25012364679160488783694082801601540025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (50024729358320977567388165603203080050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (68605507451689506092291022286869136038720601 : Int) * 1 * (50024729358320977567388165603203080050000000 : Int) = (68605507451689506092291022286869136038720601 : Int) * 25012364679160488783694082801601540025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS000G020082P04LogArgument / pow2z (1 : Int)) = N3.frac (68605507451689506092291022286869136038720601) (50024729358320977567388165603203080050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (50024729358320977567388165603203080050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50024729358320977567388165603203080049999999 rfl
  have hInt41 : (4 : Int) * 50024729358320977567388165603203080050000000 < (68605507451689506092291022286869136038720601 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5717604921784608007320404447795087916161802 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS000G020082P04LogArgument / pow2z (1 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (145 : Int) - 144 = 1 := rfl
  have he : (Nat.log2 q11EdgeS000G020082P04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G020082P04LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 68605507451689506092291022286869136038720601 : Int) - (Nat.log2 25012364679160488783694082801601540025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS000G020082P04LogArgument (1) he hBridge42
theorem q11EdgeS000G020082P04LogDown_exact : rdn (q11EdgeS000G020082P04LogArgument / pow2z q11EdgeS000G020082P04LogK) = q11EdgeS000G020082P04LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G020082P04LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G020082P04LogK]
  have hBridge8 : pow2z q11EdgeS000G020082P04LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G020082P04LogArgument = N3.frac (68605507451689506092291022286869136038720601) (25012364679160488783694082801601540025000000) := rfl
  have hInt10 : (25012364679160488783694082801601540025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (100049458716641955134776331206406160100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (68605507451689506092291022286869136038720601 : Int) * 1 * (100049458716641955134776331206406160100000000 : Int) = (68605507451689506092291022286869136038720601 : Int) * 25012364679160488783694082801601540025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G020082P04LogArgument / pow2z q11EdgeS000G020082P04LogK) = N3.frac (68605507451689506092291022286869136038720601) (100049458716641955134776331206406160100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (100049458716641955134776331206406160100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (753952636427 : Int) * 100049458716641955134776331206406160100000000 ≤ (68605507451689506092291022286869136038720601 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 99128510807905773718099877460018607275013376 rfl
  have hInt18 : (68605507451689506092291022286869136038720601 : Int) * 1099511627776 < ((753952636427 : Int)+1) * 100049458716641955134776331206406160100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 920947908736181416676453746387552824986623 rfl
  have hBridge19 : (rdn (q11EdgeS000G020082P04LogArgument / pow2z q11EdgeS000G020082P04LogK)) = N3.frac (753952636427) 1099511627776 := root129_rdn_cert (753952636427 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G020082P04LogDown = N3.frac (753952636427) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (753952636427 : Int) * 1099511627776 = (753952636427 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G020082P04LogArgument / pow2z q11EdgeS000G020082P04LogK)) = q11EdgeS000G020082P04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G020082P04LogUp_exact : rup (q11EdgeS000G020082P04LogArgument / pow2z q11EdgeS000G020082P04LogK) = q11EdgeS000G020082P04LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G020082P04LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G020082P04LogK]
  have hBridge8 : pow2z q11EdgeS000G020082P04LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G020082P04LogArgument = N3.frac (68605507451689506092291022286869136038720601) (25012364679160488783694082801601540025000000) := rfl
  have hInt10 : (25012364679160488783694082801601540025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (100049458716641955134776331206406160100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (68605507451689506092291022286869136038720601 : Int) * 1 * (100049458716641955134776331206406160100000000 : Int) = (68605507451689506092291022286869136038720601 : Int) * 25012364679160488783694082801601540025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G020082P04LogArgument / pow2z q11EdgeS000G020082P04LogK) = N3.frac (68605507451689506092291022286869136038720601) (100049458716641955134776331206406160100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (100049458716641955134776331206406160100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((753952636428 : Int)-1) * 100049458716641955134776331206406160100000000 < (68605507451689506092291022286869136038720601 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 99128510807905773718099877460018607275013375 rfl
  have hInt18 : (68605507451689506092291022286869136038720601 : Int) * 1099511627776 ≤ (753952636428 : Int) * 100049458716641955134776331206406160100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 920947908736181416676453746387552824986624 rfl
  have hBridge19 : (rup (q11EdgeS000G020082P04LogArgument / pow2z q11EdgeS000G020082P04LogK)) = N3.frac (753952636428) 1099511627776 := root129_rup_cert (753952636428 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G020082P04LogUp = N3.frac (188488159107) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (753952636428 : Int) * 274877906944 = (188488159107 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G020082P04LogArgument / pow2z q11EdgeS000G020082P04LogK)) = q11EdgeS000G020082P04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G020082P04LogY_exact : logCoordinate q11EdgeS000G020082P04LogDown = q11EdgeS000G020082P04LogY := by
  have hBridge1 : q11EdgeS000G020082P04LogDown = N3.frac (753952636427) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((753952636427 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-345558991349 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS000G020082P04LogDown - (1 : Rat)) = N3.frac (-345558991349) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((753952636427 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1853464264203 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS000G020082P04LogDown + (1 : Rat)) = N3.frac (1853464264203) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1853464264203 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1853464264203 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-345558991349 : Int) * 1099511627776 * (1853464264203 : Int) = (-345558991349 : Int) * 1099511627776 * (1853464264203 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G020082P04LogDown - (1 : Rat)) / (q11EdgeS000G020082P04LogDown + (1 : Rat))) = N3.frac (-345558991349) (1853464264203) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G020082P04LogDown = ((q11EdgeS000G020082P04LogDown - (1 : Rat)) / (q11EdgeS000G020082P04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G020082P04LogDown = N3.frac (-345558991349) (1853464264203) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G020082P04LogY = N3.frac (-345558991349) (1853464264203) := rfl
  have hInt23 : (1853464264203 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1853464264203 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-345558991349 : Int) * 1853464264203 = (-345558991349 : Int) * 1853464264203 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G020082P04LogDown = q11EdgeS000G020082P04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G020082P04LogH0 : Rat := ((5648048157555265009764247944176937115160644684870302246427985401304455339549970245788833075566682759889237949858812547181996 : Rat) / 5581988787127504644851793301669245311535530298943677762323697417970498001716978495404961169384716690875738688666475517358905)
def q11EdgeS000G020082P04LogH1 : Rat := ((553210016653509182802232082002887638393748324874164183799805569407529036955414980337391865377641291 : Rat) / 1624877128761796444409058528725808350152803656926054463585119583603251729967447421323694395038180545)
def q11EdgeS000G020082P04LogH2 : Rat := ((97012046338591085194550050700662379215805295770288147926233800149943002976 : Rat) / 472990144598954240356995393097358370515052094030092670409493304379781050505)
def q11EdgeS000G020082P04LogH3 : Rat := ((4043207217412825634415637630535450623969609073575 : Rat) / 27536811605960695791339015306002673045640065218589)
def q11EdgeS000G020082P04LogH4 : Rat := ((130852951898897287444564 : Rat) / 1145109926225856062408403)
def q11EdgeS000G020082P04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G020082P04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G020082P04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G020082P04LogP1 : Rat := ((119411016502138256839801 : Rat) / 3435329778677568187225209)
def q11EdgeS000G020082P04LogP2 : Rat := ((14258990862073935095562002277745955759377719601 : Rat) / 11801490688268869624859577988286859876702885093681)
def q11EdgeS000G020082P04LogP3 : Rat := ((1702680593134949272655572879883208697921791936238939774384324154639401 : Rat) / 40542012394196077744885319408345003187004465202579371749385140375409804329)
def q11EdgeS000G020082P04LogP4 : Rat := ((203318820404707982748004840863961300669752923004176992203346129222607853258448936414979599201 : Rat) / 139275182465296838092205016747926430013097456307947525450153107165993005425781207542030948146129761)
def q11EdgeS000G020082P04LogP5 : Rat := ((24278507018541869463994359361539343588400951137095475854804529962283558848723523955808875530635621684605415844599001 : Rat) / 478456181753786112415867997285935312417331168480886665342031207254614114432883871034710957375832859217920459028555044345049)
def q11EdgeS000G020082P04LogP6 : Rat := ((2899121202238382664198430337938787263236609841691463778430723721304295056723377383290570078991692681037059388792936108710038213192341638801 : Rat) / 1643654768971148383962694825605583044872408252404582858272981018397753320222329183636958271271933619992237512171190641876451807853063306338067140241)
theorem q11EdgeS000G020082P04LogH6_exact : hsum (q11EdgeS000G020082P04LogY ^ 2) 6 0 = q11EdgeS000G020082P04LogH6 := by
  have hBridge1 : q11EdgeS000G020082P04LogY = N3.frac (-345558991349) (1853464264203) := rfl
  have hInt2 : (1853464264203 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1853464264203 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3435329778677568187225209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-345558991349 : Int) * (-345558991349 : Int) * (3435329778677568187225209 : Int) = (119411016502138256839801 : Int) * 1853464264203 * 1853464264203 := rfl
  have hBridge6 : (q11EdgeS000G020082P04LogY * q11EdgeS000G020082P04LogY) = N3.frac (119411016502138256839801) (3435329778677568187225209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G020082P04LogY ^ 2) = (q11EdgeS000G020082P04LogY * q11EdgeS000G020082P04LogY) := pow_two q11EdgeS000G020082P04LogY
  have hBridge8 : (q11EdgeS000G020082P04LogY ^ 2) = N3.frac (119411016502138256839801) (3435329778677568187225209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G020082P04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G020082P04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G020082P04LogH5_exact : hsum (q11EdgeS000G020082P04LogY ^ 2) 5 1 = q11EdgeS000G020082P04LogH5 := by
  have hBridge1 : q11EdgeS000G020082P04LogY = N3.frac (-345558991349) (1853464264203) := rfl
  have hInt2 : (1853464264203 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1853464264203 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3435329778677568187225209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-345558991349 : Int) * (-345558991349 : Int) * (3435329778677568187225209 : Int) = (119411016502138256839801 : Int) * 1853464264203 * 1853464264203 := rfl
  have hBridge6 : (q11EdgeS000G020082P04LogY * q11EdgeS000G020082P04LogY) = N3.frac (119411016502138256839801) (3435329778677568187225209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G020082P04LogY ^ 2) = (q11EdgeS000G020082P04LogY * q11EdgeS000G020082P04LogY) := pow_two q11EdgeS000G020082P04LogY
  have hBridge8 : (q11EdgeS000G020082P04LogY ^ 2) = N3.frac (119411016502138256839801) (3435329778677568187225209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G020082P04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G020082P04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3435329778677568187225209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (119411016502138256839801 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3435329778677568187225209 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G020082P04LogY ^ 2) * q11EdgeS000G020082P04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G020082P04LogY ^ 2) * q11EdgeS000G020082P04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G020082P04LogY ^ 2) * q11EdgeS000G020082P04LogH6)) = q11EdgeS000G020082P04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G020082P04LogY ^ 2) 5 0 q11EdgeS000G020082P04LogH6 q11EdgeS000G020082P04LogH5 q11EdgeS000G020082P04LogH6_exact hBridge32
theorem q11EdgeS000G020082P04LogH4_exact : hsum (q11EdgeS000G020082P04LogY ^ 2) 4 2 = q11EdgeS000G020082P04LogH4 := by
  have hBridge1 : q11EdgeS000G020082P04LogY = N3.frac (-345558991349) (1853464264203) := rfl
  have hInt2 : (1853464264203 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1853464264203 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3435329778677568187225209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-345558991349 : Int) * (-345558991349 : Int) * (3435329778677568187225209 : Int) = (119411016502138256839801 : Int) * 1853464264203 * 1853464264203 := rfl
  have hBridge6 : (q11EdgeS000G020082P04LogY * q11EdgeS000G020082P04LogY) = N3.frac (119411016502138256839801) (3435329778677568187225209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G020082P04LogY ^ 2) = (q11EdgeS000G020082P04LogY * q11EdgeS000G020082P04LogY) := pow_two q11EdgeS000G020082P04LogY
  have hBridge8 : (q11EdgeS000G020082P04LogY ^ 2) = N3.frac (119411016502138256839801) (3435329778677568187225209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G020082P04LogH4 = N3.frac (130852951898897287444564) (1145109926225856062408403) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G020082P04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3435329778677568187225209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3435329778677568187225209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (119411016502138256839801 : Int) * (1 : Int) * (3435329778677568187225209 : Int) = (10855546954739841530891 : Int) * 3435329778677568187225209 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G020082P04LogY ^ 2) * q11EdgeS000G020082P04LogH5) = N3.frac (10855546954739841530891) (3435329778677568187225209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3435329778677568187225209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1145109926225856062408403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3435329778677568187225209 + (10855546954739841530891 : Int) * 9) * (1145109926225856062408403 : Int) = (130852951898897287444564 : Int) * 9 * 3435329778677568187225209 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G020082P04LogY ^ 2) * q11EdgeS000G020082P04LogH5)) = N3.frac (130852951898897287444564) (1145109926225856062408403) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1145109926225856062408403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1145109926225856062408403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (130852951898897287444564 : Int) * 1145109926225856062408403 = (130852951898897287444564 : Int) * 1145109926225856062408403 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G020082P04LogY ^ 2) * q11EdgeS000G020082P04LogH5)) = q11EdgeS000G020082P04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G020082P04LogY ^ 2) 4 1 q11EdgeS000G020082P04LogH5 q11EdgeS000G020082P04LogH4 q11EdgeS000G020082P04LogH5_exact hBridge32
theorem q11EdgeS000G020082P04LogH3_exact : hsum (q11EdgeS000G020082P04LogY ^ 2) 3 3 = q11EdgeS000G020082P04LogH3 := by
  have hBridge1 : q11EdgeS000G020082P04LogY = N3.frac (-345558991349) (1853464264203) := rfl
  have hInt2 : (1853464264203 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1853464264203 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3435329778677568187225209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-345558991349 : Int) * (-345558991349 : Int) * (3435329778677568187225209 : Int) = (119411016502138256839801 : Int) * 1853464264203 * 1853464264203 := rfl
  have hBridge6 : (q11EdgeS000G020082P04LogY * q11EdgeS000G020082P04LogY) = N3.frac (119411016502138256839801) (3435329778677568187225209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G020082P04LogY ^ 2) = (q11EdgeS000G020082P04LogY * q11EdgeS000G020082P04LogY) := pow_two q11EdgeS000G020082P04LogY
  have hBridge8 : (q11EdgeS000G020082P04LogY ^ 2) = N3.frac (119411016502138256839801) (3435329778677568187225209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G020082P04LogH3 = N3.frac (4043207217412825634415637630535450623969609073575) (27536811605960695791339015306002673045640065218589) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G020082P04LogH4 = N3.frac (130852951898897287444564) (1145109926225856062408403) := rfl
  have hInt19 : (3435329778677568187225209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1145109926225856062408403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3933830229422956541619859329428953292234295031227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (119411016502138256839801 : Int) * (130852951898897287444564 : Int) * (3933830229422956541619859329428953292234295031227 : Int) = (15625283998552727542254043015213904533616291764 : Int) * 3435329778677568187225209 * 1145109926225856062408403 := rfl
  have hBridge23 : ((q11EdgeS000G020082P04LogY ^ 2) * q11EdgeS000G020082P04LogH4) = N3.frac (15625283998552727542254043015213904533616291764) (3933830229422956541619859329428953292234295031227) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3933830229422956541619859329428953292234295031227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (27536811605960695791339015306002673045640065218589 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3933830229422956541619859329428953292234295031227 + (15625283998552727542254043015213904533616291764 : Int) * 7) * (27536811605960695791339015306002673045640065218589 : Int) = (4043207217412825634415637630535450623969609073575 : Int) * 7 * 3933830229422956541619859329428953292234295031227 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G020082P04LogY ^ 2) * q11EdgeS000G020082P04LogH4)) = N3.frac (4043207217412825634415637630535450623969609073575) (27536811605960695791339015306002673045640065218589) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (27536811605960695791339015306002673045640065218589 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (27536811605960695791339015306002673045640065218589 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4043207217412825634415637630535450623969609073575 : Int) * 27536811605960695791339015306002673045640065218589 = (4043207217412825634415637630535450623969609073575 : Int) * 27536811605960695791339015306002673045640065218589 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G020082P04LogY ^ 2) * q11EdgeS000G020082P04LogH4)) = q11EdgeS000G020082P04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G020082P04LogY ^ 2) 3 2 q11EdgeS000G020082P04LogH4 q11EdgeS000G020082P04LogH3 q11EdgeS000G020082P04LogH4_exact hBridge32
theorem q11EdgeS000G020082P04LogH2_exact : hsum (q11EdgeS000G020082P04LogY ^ 2) 2 4 = q11EdgeS000G020082P04LogH2 := by
  have hBridge1 : q11EdgeS000G020082P04LogY = N3.frac (-345558991349) (1853464264203) := rfl
  have hInt2 : (1853464264203 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1853464264203 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3435329778677568187225209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-345558991349 : Int) * (-345558991349 : Int) * (3435329778677568187225209 : Int) = (119411016502138256839801 : Int) * 1853464264203 * 1853464264203 := rfl
  have hBridge6 : (q11EdgeS000G020082P04LogY * q11EdgeS000G020082P04LogY) = N3.frac (119411016502138256839801) (3435329778677568187225209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G020082P04LogY ^ 2) = (q11EdgeS000G020082P04LogY * q11EdgeS000G020082P04LogY) := pow_two q11EdgeS000G020082P04LogY
  have hBridge8 : (q11EdgeS000G020082P04LogY ^ 2) = N3.frac (119411016502138256839801) (3435329778677568187225209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G020082P04LogH2 = N3.frac (97012046338591085194550050700662379215805295770288147926233800149943002976) (472990144598954240356995393097358370515052094030092670409493304379781050505) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G020082P04LogH3 = N3.frac (4043207217412825634415637630535450623969609073575) (27536811605960695791339015306002673045640065218589) := rfl
  have hInt19 : (3435329778677568187225209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (27536811605960695791339015306002673045640065218589 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (94598028919790848071399078619471674103010418806018534081898660875956210101 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (119411016502138256839801 : Int) * (4043207217412825634415637630535450623969609073575 : Int) * (94598028919790848071399078619471674103010418806018534081898660875956210101 : Int) = (482803483760047424630194416238141022558975392853922768867027854797358575 : Int) * 3435329778677568187225209 * 27536811605960695791339015306002673045640065218589 := rfl
  have hBridge23 : ((q11EdgeS000G020082P04LogY ^ 2) * q11EdgeS000G020082P04LogH3) = N3.frac (482803483760047424630194416238141022558975392853922768867027854797358575) (94598028919790848071399078619471674103010418806018534081898660875956210101) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (94598028919790848071399078619471674103010418806018534081898660875956210101 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (472990144598954240356995393097358370515052094030092670409493304379781050505 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 94598028919790848071399078619471674103010418806018534081898660875956210101 + (482803483760047424630194416238141022558975392853922768867027854797358575 : Int) * 5) * (472990144598954240356995393097358370515052094030092670409493304379781050505 : Int) = (97012046338591085194550050700662379215805295770288147926233800149943002976 : Int) * 5 * 94598028919790848071399078619471674103010418806018534081898660875956210101 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G020082P04LogY ^ 2) * q11EdgeS000G020082P04LogH3)) = N3.frac (97012046338591085194550050700662379215805295770288147926233800149943002976) (472990144598954240356995393097358370515052094030092670409493304379781050505) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (472990144598954240356995393097358370515052094030092670409493304379781050505 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (472990144598954240356995393097358370515052094030092670409493304379781050505 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (97012046338591085194550050700662379215805295770288147926233800149943002976 : Int) * 472990144598954240356995393097358370515052094030092670409493304379781050505 = (97012046338591085194550050700662379215805295770288147926233800149943002976 : Int) * 472990144598954240356995393097358370515052094030092670409493304379781050505 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G020082P04LogY ^ 2) * q11EdgeS000G020082P04LogH3)) = q11EdgeS000G020082P04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G020082P04LogY ^ 2) 2 3 q11EdgeS000G020082P04LogH3 q11EdgeS000G020082P04LogH2 q11EdgeS000G020082P04LogH3_exact hBridge32
theorem q11EdgeS000G020082P04LogH1_exact : hsum (q11EdgeS000G020082P04LogY ^ 2) 1 5 = q11EdgeS000G020082P04LogH1 := by
  have hBridge1 : q11EdgeS000G020082P04LogY = N3.frac (-345558991349) (1853464264203) := rfl
  have hInt2 : (1853464264203 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1853464264203 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3435329778677568187225209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-345558991349 : Int) * (-345558991349 : Int) * (3435329778677568187225209 : Int) = (119411016502138256839801 : Int) * 1853464264203 * 1853464264203 := rfl
  have hBridge6 : (q11EdgeS000G020082P04LogY * q11EdgeS000G020082P04LogY) = N3.frac (119411016502138256839801) (3435329778677568187225209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G020082P04LogY ^ 2) = (q11EdgeS000G020082P04LogY * q11EdgeS000G020082P04LogY) := pow_two q11EdgeS000G020082P04LogY
  have hBridge8 : (q11EdgeS000G020082P04LogY ^ 2) = N3.frac (119411016502138256839801) (3435329778677568187225209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G020082P04LogH1 = N3.frac (553210016653509182802232082002887638393748324874164183799805569407529036955414980337391865377641291) (1624877128761796444409058528725808350152803656926054463585119583603251729967447421323694395038180545) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G020082P04LogH2 = N3.frac (97012046338591085194550050700662379215805295770288147926233800149943002976) (472990144598954240356995393097358370515052094030092670409493304379781050505) := rfl
  have hInt19 : (3435329778677568187225209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (472990144598954240356995393097358370515052094030092670409493304379781050505 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1624877128761796444409058528725808350152803656926054463585119583603251729967447421323694395038180545 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (119411016502138256839801 : Int) * (97012046338591085194550050700662379215805295770288147926233800149943002976 : Int) * (1624877128761796444409058528725808350152803656926054463585119583603251729967447421323694395038180545 : Int) = (11584307066243701332545905760951521676147105898812695938099041539778460299599173229493733698247776 : Int) * 3435329778677568187225209 * 472990144598954240356995393097358370515052094030092670409493304379781050505 := rfl
  have hBridge23 : ((q11EdgeS000G020082P04LogY ^ 2) * q11EdgeS000G020082P04LogH2) = N3.frac (11584307066243701332545905760951521676147105898812695938099041539778460299599173229493733698247776) (1624877128761796444409058528725808350152803656926054463585119583603251729967447421323694395038180545) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1624877128761796444409058528725808350152803656926054463585119583603251729967447421323694395038180545 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1624877128761796444409058528725808350152803656926054463585119583603251729967447421323694395038180545 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1624877128761796444409058528725808350152803656926054463585119583603251729967447421323694395038180545 + (11584307066243701332545905760951521676147105898812695938099041539778460299599173229493733698247776 : Int) * 3) * (1624877128761796444409058528725808350152803656926054463585119583603251729967447421323694395038180545 : Int) = (553210016653509182802232082002887638393748324874164183799805569407529036955414980337391865377641291 : Int) * 3 * 1624877128761796444409058528725808350152803656926054463585119583603251729967447421323694395038180545 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G020082P04LogY ^ 2) * q11EdgeS000G020082P04LogH2)) = N3.frac (553210016653509182802232082002887638393748324874164183799805569407529036955414980337391865377641291) (1624877128761796444409058528725808350152803656926054463585119583603251729967447421323694395038180545) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1624877128761796444409058528725808350152803656926054463585119583603251729967447421323694395038180545 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1624877128761796444409058528725808350152803656926054463585119583603251729967447421323694395038180545 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (553210016653509182802232082002887638393748324874164183799805569407529036955414980337391865377641291 : Int) * 1624877128761796444409058528725808350152803656926054463585119583603251729967447421323694395038180545 = (553210016653509182802232082002887638393748324874164183799805569407529036955414980337391865377641291 : Int) * 1624877128761796444409058528725808350152803656926054463585119583603251729967447421323694395038180545 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G020082P04LogY ^ 2) * q11EdgeS000G020082P04LogH2)) = q11EdgeS000G020082P04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G020082P04LogY ^ 2) 1 4 q11EdgeS000G020082P04LogH2 q11EdgeS000G020082P04LogH1 q11EdgeS000G020082P04LogH2_exact hBridge32
theorem q11EdgeS000G020082P04LogH0_exact : hsum (q11EdgeS000G020082P04LogY ^ 2) 0 6 = q11EdgeS000G020082P04LogH0 := by
  have hBridge1 : q11EdgeS000G020082P04LogY = N3.frac (-345558991349) (1853464264203) := rfl
  have hInt2 : (1853464264203 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1853464264203 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3435329778677568187225209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-345558991349 : Int) * (-345558991349 : Int) * (3435329778677568187225209 : Int) = (119411016502138256839801 : Int) * 1853464264203 * 1853464264203 := rfl
  have hBridge6 : (q11EdgeS000G020082P04LogY * q11EdgeS000G020082P04LogY) = N3.frac (119411016502138256839801) (3435329778677568187225209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G020082P04LogY ^ 2) = (q11EdgeS000G020082P04LogY * q11EdgeS000G020082P04LogY) := pow_two q11EdgeS000G020082P04LogY
  have hBridge8 : (q11EdgeS000G020082P04LogY ^ 2) = N3.frac (119411016502138256839801) (3435329778677568187225209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G020082P04LogH0 = N3.frac (5648048157555265009764247944176937115160644684870302246427985401304455339549970245788833075566682759889237949858812547181996) (5581988787127504644851793301669245311535530298943677762323697417970498001716978495404961169384716690875738688666475517358905) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G020082P04LogH1 = N3.frac (553210016653509182802232082002887638393748324874164183799805569407529036955414980337391865377641291) (1624877128761796444409058528725808350152803656926054463585119583603251729967447421323694395038180545) := rfl
  have hInt19 : (3435329778677568187225209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1624877128761796444409058528725808350152803656926054463585119583603251729967447421323694395038180545 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5581988787127504644851793301669245311535530298943677762323697417970498001716978495404961169384716690875738688666475517358905 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (119411016502138256839801 : Int) * (553210016653509182802232082002887638393748324874164183799805569407529036955414980337391865377641291 : Int) * (5581988787127504644851793301669245311535530298943677762323697417970498001716978495404961169384716690875738688666475517358905 : Int) = (66059370427760364912454642507691803625114385926624484104287983333957337832991750383871906181966069013499261192337029823091 : Int) * 3435329778677568187225209 * 1624877128761796444409058528725808350152803656926054463585119583603251729967447421323694395038180545 := rfl
  have hBridge23 : ((q11EdgeS000G020082P04LogY ^ 2) * q11EdgeS000G020082P04LogH1) = N3.frac (66059370427760364912454642507691803625114385926624484104287983333957337832991750383871906181966069013499261192337029823091) (5581988787127504644851793301669245311535530298943677762323697417970498001716978495404961169384716690875738688666475517358905) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5581988787127504644851793301669245311535530298943677762323697417970498001716978495404961169384716690875738688666475517358905 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5581988787127504644851793301669245311535530298943677762323697417970498001716978495404961169384716690875738688666475517358905 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 5581988787127504644851793301669245311535530298943677762323697417970498001716978495404961169384716690875738688666475517358905 + (66059370427760364912454642507691803625114385926624484104287983333957337832991750383871906181966069013499261192337029823091 : Int) * 1) * (5581988787127504644851793301669245311535530298943677762323697417970498001716978495404961169384716690875738688666475517358905 : Int) = (5648048157555265009764247944176937115160644684870302246427985401304455339549970245788833075566682759889237949858812547181996 : Int) * 1 * 5581988787127504644851793301669245311535530298943677762323697417970498001716978495404961169384716690875738688666475517358905 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G020082P04LogY ^ 2) * q11EdgeS000G020082P04LogH1)) = N3.frac (5648048157555265009764247944176937115160644684870302246427985401304455339549970245788833075566682759889237949858812547181996) (5581988787127504644851793301669245311535530298943677762323697417970498001716978495404961169384716690875738688666475517358905) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5581988787127504644851793301669245311535530298943677762323697417970498001716978495404961169384716690875738688666475517358905 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5581988787127504644851793301669245311535530298943677762323697417970498001716978495404961169384716690875738688666475517358905 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5648048157555265009764247944176937115160644684870302246427985401304455339549970245788833075566682759889237949858812547181996 : Int) * 5581988787127504644851793301669245311535530298943677762323697417970498001716978495404961169384716690875738688666475517358905 = (5648048157555265009764247944176937115160644684870302246427985401304455339549970245788833075566682759889237949858812547181996 : Int) * 5581988787127504644851793301669245311535530298943677762323697417970498001716978495404961169384716690875738688666475517358905 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G020082P04LogY ^ 2) * q11EdgeS000G020082P04LogH1)) = q11EdgeS000G020082P04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G020082P04LogY ^ 2) 0 5 q11EdgeS000G020082P04LogH1 q11EdgeS000G020082P04LogH0 q11EdgeS000G020082P04LogH1_exact hBridge32
theorem q11EdgeS000G020082P04LogP0_exact : (q11EdgeS000G020082P04LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G020082P04LogP0 := by
  have hBridge1 : q11EdgeS000G020082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G020082P04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G020082P04LogP1_exact : (q11EdgeS000G020082P04LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G020082P04LogP1 := by
  have hBridge1 : q11EdgeS000G020082P04LogP1 = N3.frac (119411016502138256839801) (3435329778677568187225209) := rfl
  have hBridge2 : q11EdgeS000G020082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G020082P04LogY = N3.frac (-345558991349) (1853464264203) := rfl
  have hInt4 : (1853464264203 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1853464264203 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3435329778677568187225209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-345558991349 : Int) * (-345558991349 : Int) * (3435329778677568187225209 : Int) = (119411016502138256839801 : Int) * 1853464264203 * 1853464264203 := rfl
  have hBridge8 : (q11EdgeS000G020082P04LogY * q11EdgeS000G020082P04LogY) = N3.frac (119411016502138256839801) (3435329778677568187225209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G020082P04LogY ^ 2) = (q11EdgeS000G020082P04LogY * q11EdgeS000G020082P04LogY) := pow_two q11EdgeS000G020082P04LogY
  have hBridge10 : (q11EdgeS000G020082P04LogY ^ 2) = N3.frac (119411016502138256839801) (3435329778677568187225209) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3435329778677568187225209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3435329778677568187225209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (119411016502138256839801 : Int) * (3435329778677568187225209 : Int) = (119411016502138256839801 : Int) * 1 * 3435329778677568187225209 := rfl
  have hBridge15 : (q11EdgeS000G020082P04LogP0 * (q11EdgeS000G020082P04LogY ^ 2)) = N3.frac (119411016502138256839801) (3435329778677568187225209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3435329778677568187225209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3435329778677568187225209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (119411016502138256839801 : Int) * 3435329778677568187225209 = (119411016502138256839801 : Int) * 3435329778677568187225209 := rfl
  have hBridge19 : (q11EdgeS000G020082P04LogP0 * (q11EdgeS000G020082P04LogY ^ 2)) = q11EdgeS000G020082P04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G020082P04LogY ^ 2) 0 q11EdgeS000G020082P04LogP0 q11EdgeS000G020082P04LogP1 q11EdgeS000G020082P04LogP0_exact hBridge19
theorem q11EdgeS000G020082P04LogP2_exact : (q11EdgeS000G020082P04LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G020082P04LogP2 := by
  have hBridge1 : q11EdgeS000G020082P04LogP2 = N3.frac (14258990862073935095562002277745955759377719601) (11801490688268869624859577988286859876702885093681) := rfl
  have hBridge2 : q11EdgeS000G020082P04LogP1 = N3.frac (119411016502138256839801) (3435329778677568187225209) := rfl
  have hBridge3 : q11EdgeS000G020082P04LogY = N3.frac (-345558991349) (1853464264203) := rfl
  have hInt4 : (1853464264203 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1853464264203 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3435329778677568187225209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-345558991349 : Int) * (-345558991349 : Int) * (3435329778677568187225209 : Int) = (119411016502138256839801 : Int) * 1853464264203 * 1853464264203 := rfl
  have hBridge8 : (q11EdgeS000G020082P04LogY * q11EdgeS000G020082P04LogY) = N3.frac (119411016502138256839801) (3435329778677568187225209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G020082P04LogY ^ 2) = (q11EdgeS000G020082P04LogY * q11EdgeS000G020082P04LogY) := pow_two q11EdgeS000G020082P04LogY
  have hBridge10 : (q11EdgeS000G020082P04LogY ^ 2) = N3.frac (119411016502138256839801) (3435329778677568187225209) := hBridge9.trans hBridge8
  have hInt11 : (3435329778677568187225209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3435329778677568187225209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11801490688268869624859577988286859876702885093681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (119411016502138256839801 : Int) * (119411016502138256839801 : Int) * (11801490688268869624859577988286859876702885093681 : Int) = (14258990862073935095562002277745955759377719601 : Int) * 3435329778677568187225209 * 3435329778677568187225209 := rfl
  have hBridge15 : (q11EdgeS000G020082P04LogP1 * (q11EdgeS000G020082P04LogY ^ 2)) = N3.frac (14258990862073935095562002277745955759377719601) (11801490688268869624859577988286859876702885093681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11801490688268869624859577988286859876702885093681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11801490688268869624859577988286859876702885093681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (14258990862073935095562002277745955759377719601 : Int) * 11801490688268869624859577988286859876702885093681 = (14258990862073935095562002277745955759377719601 : Int) * 11801490688268869624859577988286859876702885093681 := rfl
  have hBridge19 : (q11EdgeS000G020082P04LogP1 * (q11EdgeS000G020082P04LogY ^ 2)) = q11EdgeS000G020082P04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G020082P04LogY ^ 2) 1 q11EdgeS000G020082P04LogP1 q11EdgeS000G020082P04LogP2 q11EdgeS000G020082P04LogP1_exact hBridge19
theorem q11EdgeS000G020082P04LogP3_exact : (q11EdgeS000G020082P04LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G020082P04LogP3 := by
  have hBridge1 : q11EdgeS000G020082P04LogP3 = N3.frac (1702680593134949272655572879883208697921791936238939774384324154639401) (40542012394196077744885319408345003187004465202579371749385140375409804329) := rfl
  have hBridge2 : q11EdgeS000G020082P04LogP2 = N3.frac (14258990862073935095562002277745955759377719601) (11801490688268869624859577988286859876702885093681) := rfl
  have hBridge3 : q11EdgeS000G020082P04LogY = N3.frac (-345558991349) (1853464264203) := rfl
  have hInt4 : (1853464264203 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1853464264203 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3435329778677568187225209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-345558991349 : Int) * (-345558991349 : Int) * (3435329778677568187225209 : Int) = (119411016502138256839801 : Int) * 1853464264203 * 1853464264203 := rfl
  have hBridge8 : (q11EdgeS000G020082P04LogY * q11EdgeS000G020082P04LogY) = N3.frac (119411016502138256839801) (3435329778677568187225209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G020082P04LogY ^ 2) = (q11EdgeS000G020082P04LogY * q11EdgeS000G020082P04LogY) := pow_two q11EdgeS000G020082P04LogY
  have hBridge10 : (q11EdgeS000G020082P04LogY ^ 2) = N3.frac (119411016502138256839801) (3435329778677568187225209) := hBridge9.trans hBridge8
  have hInt11 : (11801490688268869624859577988286859876702885093681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3435329778677568187225209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (40542012394196077744885319408345003187004465202579371749385140375409804329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14258990862073935095562002277745955759377719601 : Int) * (119411016502138256839801 : Int) * (40542012394196077744885319408345003187004465202579371749385140375409804329 : Int) = (1702680593134949272655572879883208697921791936238939774384324154639401 : Int) * 11801490688268869624859577988286859876702885093681 * 3435329778677568187225209 := rfl
  have hBridge15 : (q11EdgeS000G020082P04LogP2 * (q11EdgeS000G020082P04LogY ^ 2)) = N3.frac (1702680593134949272655572879883208697921791936238939774384324154639401) (40542012394196077744885319408345003187004465202579371749385140375409804329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (40542012394196077744885319408345003187004465202579371749385140375409804329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (40542012394196077744885319408345003187004465202579371749385140375409804329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1702680593134949272655572879883208697921791936238939774384324154639401 : Int) * 40542012394196077744885319408345003187004465202579371749385140375409804329 = (1702680593134949272655572879883208697921791936238939774384324154639401 : Int) * 40542012394196077744885319408345003187004465202579371749385140375409804329 := rfl
  have hBridge19 : (q11EdgeS000G020082P04LogP2 * (q11EdgeS000G020082P04LogY ^ 2)) = q11EdgeS000G020082P04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G020082P04LogY ^ 2) 2 q11EdgeS000G020082P04LogP2 q11EdgeS000G020082P04LogP3 q11EdgeS000G020082P04LogP2_exact hBridge19
theorem q11EdgeS000G020082P04LogP4_exact : (q11EdgeS000G020082P04LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G020082P04LogP4 := by
  have hBridge1 : q11EdgeS000G020082P04LogP4 = N3.frac (203318820404707982748004840863961300669752923004176992203346129222607853258448936414979599201) (139275182465296838092205016747926430013097456307947525450153107165993005425781207542030948146129761) := rfl
  have hBridge2 : q11EdgeS000G020082P04LogP3 = N3.frac (1702680593134949272655572879883208697921791936238939774384324154639401) (40542012394196077744885319408345003187004465202579371749385140375409804329) := rfl
  have hBridge3 : q11EdgeS000G020082P04LogY = N3.frac (-345558991349) (1853464264203) := rfl
  have hInt4 : (1853464264203 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1853464264203 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3435329778677568187225209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-345558991349 : Int) * (-345558991349 : Int) * (3435329778677568187225209 : Int) = (119411016502138256839801 : Int) * 1853464264203 * 1853464264203 := rfl
  have hBridge8 : (q11EdgeS000G020082P04LogY * q11EdgeS000G020082P04LogY) = N3.frac (119411016502138256839801) (3435329778677568187225209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G020082P04LogY ^ 2) = (q11EdgeS000G020082P04LogY * q11EdgeS000G020082P04LogY) := pow_two q11EdgeS000G020082P04LogY
  have hBridge10 : (q11EdgeS000G020082P04LogY ^ 2) = N3.frac (119411016502138256839801) (3435329778677568187225209) := hBridge9.trans hBridge8
  have hInt11 : (40542012394196077744885319408345003187004465202579371749385140375409804329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3435329778677568187225209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (139275182465296838092205016747926430013097456307947525450153107165993005425781207542030948146129761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1702680593134949272655572879883208697921791936238939774384324154639401 : Int) * (119411016502138256839801 : Int) * (139275182465296838092205016747926430013097456307947525450153107165993005425781207542030948146129761 : Int) = (203318820404707982748004840863961300669752923004176992203346129222607853258448936414979599201 : Int) * 40542012394196077744885319408345003187004465202579371749385140375409804329 * 3435329778677568187225209 := rfl
  have hBridge15 : (q11EdgeS000G020082P04LogP3 * (q11EdgeS000G020082P04LogY ^ 2)) = N3.frac (203318820404707982748004840863961300669752923004176992203346129222607853258448936414979599201) (139275182465296838092205016747926430013097456307947525450153107165993005425781207542030948146129761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (139275182465296838092205016747926430013097456307947525450153107165993005425781207542030948146129761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (139275182465296838092205016747926430013097456307947525450153107165993005425781207542030948146129761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (203318820404707982748004840863961300669752923004176992203346129222607853258448936414979599201 : Int) * 139275182465296838092205016747926430013097456307947525450153107165993005425781207542030948146129761 = (203318820404707982748004840863961300669752923004176992203346129222607853258448936414979599201 : Int) * 139275182465296838092205016747926430013097456307947525450153107165993005425781207542030948146129761 := rfl
  have hBridge19 : (q11EdgeS000G020082P04LogP3 * (q11EdgeS000G020082P04LogY ^ 2)) = q11EdgeS000G020082P04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G020082P04LogY ^ 2) 3 q11EdgeS000G020082P04LogP3 q11EdgeS000G020082P04LogP4 q11EdgeS000G020082P04LogP3_exact hBridge19
theorem q11EdgeS000G020082P04LogP5_exact : (q11EdgeS000G020082P04LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G020082P04LogP5 := by
  have hBridge1 : q11EdgeS000G020082P04LogP5 = N3.frac (24278507018541869463994359361539343588400951137095475854804529962283558848723523955808875530635621684605415844599001) (478456181753786112415867997285935312417331168480886665342031207254614114432883871034710957375832859217920459028555044345049) := rfl
  have hBridge2 : q11EdgeS000G020082P04LogP4 = N3.frac (203318820404707982748004840863961300669752923004176992203346129222607853258448936414979599201) (139275182465296838092205016747926430013097456307947525450153107165993005425781207542030948146129761) := rfl
  have hBridge3 : q11EdgeS000G020082P04LogY = N3.frac (-345558991349) (1853464264203) := rfl
  have hInt4 : (1853464264203 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1853464264203 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3435329778677568187225209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-345558991349 : Int) * (-345558991349 : Int) * (3435329778677568187225209 : Int) = (119411016502138256839801 : Int) * 1853464264203 * 1853464264203 := rfl
  have hBridge8 : (q11EdgeS000G020082P04LogY * q11EdgeS000G020082P04LogY) = N3.frac (119411016502138256839801) (3435329778677568187225209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G020082P04LogY ^ 2) = (q11EdgeS000G020082P04LogY * q11EdgeS000G020082P04LogY) := pow_two q11EdgeS000G020082P04LogY
  have hBridge10 : (q11EdgeS000G020082P04LogY ^ 2) = N3.frac (119411016502138256839801) (3435329778677568187225209) := hBridge9.trans hBridge8
  have hInt11 : (139275182465296838092205016747926430013097456307947525450153107165993005425781207542030948146129761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3435329778677568187225209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (478456181753786112415867997285935312417331168480886665342031207254614114432883871034710957375832859217920459028555044345049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (203318820404707982748004840863961300669752923004176992203346129222607853258448936414979599201 : Int) * (119411016502138256839801 : Int) * (478456181753786112415867997285935312417331168480886665342031207254614114432883871034710957375832859217920459028555044345049 : Int) = (24278507018541869463994359361539343588400951137095475854804529962283558848723523955808875530635621684605415844599001 : Int) * 139275182465296838092205016747926430013097456307947525450153107165993005425781207542030948146129761 * 3435329778677568187225209 := rfl
  have hBridge15 : (q11EdgeS000G020082P04LogP4 * (q11EdgeS000G020082P04LogY ^ 2)) = N3.frac (24278507018541869463994359361539343588400951137095475854804529962283558848723523955808875530635621684605415844599001) (478456181753786112415867997285935312417331168480886665342031207254614114432883871034710957375832859217920459028555044345049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (478456181753786112415867997285935312417331168480886665342031207254614114432883871034710957375832859217920459028555044345049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (478456181753786112415867997285935312417331168480886665342031207254614114432883871034710957375832859217920459028555044345049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (24278507018541869463994359361539343588400951137095475854804529962283558848723523955808875530635621684605415844599001 : Int) * 478456181753786112415867997285935312417331168480886665342031207254614114432883871034710957375832859217920459028555044345049 = (24278507018541869463994359361539343588400951137095475854804529962283558848723523955808875530635621684605415844599001 : Int) * 478456181753786112415867997285935312417331168480886665342031207254614114432883871034710957375832859217920459028555044345049 := rfl
  have hBridge19 : (q11EdgeS000G020082P04LogP4 * (q11EdgeS000G020082P04LogY ^ 2)) = q11EdgeS000G020082P04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G020082P04LogY ^ 2) 4 q11EdgeS000G020082P04LogP4 q11EdgeS000G020082P04LogP5 q11EdgeS000G020082P04LogP4_exact hBridge19
theorem q11EdgeS000G020082P04LogP6_exact : (q11EdgeS000G020082P04LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G020082P04LogP6 := by
  have hBridge1 : q11EdgeS000G020082P04LogP6 = N3.frac (2899121202238382664198430337938787263236609841691463778430723721304295056723377383290570078991692681037059388792936108710038213192341638801) (1643654768971148383962694825605583044872408252404582858272981018397753320222329183636958271271933619992237512171190641876451807853063306338067140241) := rfl
  have hBridge2 : q11EdgeS000G020082P04LogP5 = N3.frac (24278507018541869463994359361539343588400951137095475854804529962283558848723523955808875530635621684605415844599001) (478456181753786112415867997285935312417331168480886665342031207254614114432883871034710957375832859217920459028555044345049) := rfl
  have hBridge3 : q11EdgeS000G020082P04LogY = N3.frac (-345558991349) (1853464264203) := rfl
  have hInt4 : (1853464264203 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1853464264203 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3435329778677568187225209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-345558991349 : Int) * (-345558991349 : Int) * (3435329778677568187225209 : Int) = (119411016502138256839801 : Int) * 1853464264203 * 1853464264203 := rfl
  have hBridge8 : (q11EdgeS000G020082P04LogY * q11EdgeS000G020082P04LogY) = N3.frac (119411016502138256839801) (3435329778677568187225209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G020082P04LogY ^ 2) = (q11EdgeS000G020082P04LogY * q11EdgeS000G020082P04LogY) := pow_two q11EdgeS000G020082P04LogY
  have hBridge10 : (q11EdgeS000G020082P04LogY ^ 2) = N3.frac (119411016502138256839801) (3435329778677568187225209) := hBridge9.trans hBridge8
  have hInt11 : (478456181753786112415867997285935312417331168480886665342031207254614114432883871034710957375832859217920459028555044345049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3435329778677568187225209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1643654768971148383962694825605583044872408252404582858272981018397753320222329183636958271271933619992237512171190641876451807853063306338067140241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (24278507018541869463994359361539343588400951137095475854804529962283558848723523955808875530635621684605415844599001 : Int) * (119411016502138256839801 : Int) * (1643654768971148383962694825605583044872408252404582858272981018397753320222329183636958271271933619992237512171190641876451807853063306338067140241 : Int) = (2899121202238382664198430337938787263236609841691463778430723721304295056723377383290570078991692681037059388792936108710038213192341638801 : Int) * 478456181753786112415867997285935312417331168480886665342031207254614114432883871034710957375832859217920459028555044345049 * 3435329778677568187225209 := rfl
  have hBridge15 : (q11EdgeS000G020082P04LogP5 * (q11EdgeS000G020082P04LogY ^ 2)) = N3.frac (2899121202238382664198430337938787263236609841691463778430723721304295056723377383290570078991692681037059388792936108710038213192341638801) (1643654768971148383962694825605583044872408252404582858272981018397753320222329183636958271271933619992237512171190641876451807853063306338067140241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1643654768971148383962694825605583044872408252404582858272981018397753320222329183636958271271933619992237512171190641876451807853063306338067140241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1643654768971148383962694825605583044872408252404582858272981018397753320222329183636958271271933619992237512171190641876451807853063306338067140241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2899121202238382664198430337938787263236609841691463778430723721304295056723377383290570078991692681037059388792936108710038213192341638801 : Int) * 1643654768971148383962694825605583044872408252404582858272981018397753320222329183636958271271933619992237512171190641876451807853063306338067140241 = (2899121202238382664198430337938787263236609841691463778430723721304295056723377383290570078991692681037059388792936108710038213192341638801 : Int) * 1643654768971148383962694825605583044872408252404582858272981018397753320222329183636958271271933619992237512171190641876451807853063306338067140241 := rfl
  have hBridge19 : (q11EdgeS000G020082P04LogP5 * (q11EdgeS000G020082P04LogY ^ 2)) = q11EdgeS000G020082P04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G020082P04LogY ^ 2) 5 q11EdgeS000G020082P04LogP5 q11EdgeS000G020082P04LogP6 q11EdgeS000G020082P04LogP5_exact hBridge19
def q11EdgeS000G020082P04LogPositive : QI := ⟨((1109410008323 : Rat) / 1099511627776), ((34669062807 : Rat) / 34359738368)⟩
theorem q11EdgeS000G020082P04LogPositive_exact : logPos q11EdgeS000G020082P04LogArgument q11EdgeS000G020082P04LogK = q11EdgeS000G020082P04LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G020082P04LogArgument q11EdgeS000G020082P04LogK q11EdgeS000G020082P04LogDown q11EdgeS000G020082P04LogUp q11EdgeS000G020082P04LogY q11EdgeS000G020082P04LogH0 q11EdgeS000G020082P04LogP6 q11EdgeS000G020082P04LogPositive
    q11EdgeS000G020082P04LogDown_exact q11EdgeS000G020082P04LogUp_exact q11EdgeS000G020082P04LogY_exact q11EdgeS000G020082P04LogH0_exact q11EdgeS000G020082P04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G020082P04LogDown = N3.frac (753952636427) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G020082P04LogUp = N3.frac (188488159107) (274877906944) := rfl
  have hBridge6 : q11EdgeS000G020082P04LogY = N3.frac (-345558991349) (1853464264203) := rfl
  have hBridge7 : q11EdgeS000G020082P04LogH0 = N3.frac (5648048157555265009764247944176937115160644684870302246427985401304455339549970245788833075566682759889237949858812547181996) (5581988787127504644851793301669245311535530298943677762323697417970498001716978495404961169384716690875738688666475517358905) := rfl
  have hBridge8 : q11EdgeS000G020082P04LogP6 = N3.frac (2899121202238382664198430337938787263236609841691463778430723721304295056723377383290570078991692681037059388792936108710038213192341638801) (1643654768971148383962694825605583044872408252404582858272981018397753320222329183636958271271933619992237512171190641876451807853063306338067140241) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (753952636427 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 753952636426 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G020082P04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1853464264203 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1853464264202 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-345558991349 : Int) * 1 < (0 : Int) * 1853464264203 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 345558991348 rfl
  have hBridge16 : q11EdgeS000G020082P04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G020082P04LogY) = N3.frac (345558991349) (1853464264203) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-345558991349) (1853464264203))
  have hInt18 : (1853464264203 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (5581988787127504644851793301669245311535530298943677762323697417970498001716978495404961169384716690875738688666475517358905 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (10346016740122676794513693903863431773019509173623056331884025350309100028313841377638130370329430371687614012293309140054936609694777715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-345558991349 : Int) * (5648048157555265009764247944176937115160644684870302246427985401304455339549970245788833075566682759889237949858812547181996 : Int) * (10346016740122676794513693903863431773019509173623056331884025350309100028313841377638130370329430371687614012293309140054936609694777715 : Int) = (-1951733824415375210498526155871329247503114233404359605160423473440864575994705025717750772440552391097192620913463900763076010092552604 : Int) * 1853464264203 * 5581988787127504644851793301669245311535530298943677762323697417970498001716978495404961169384716690875738688666475517358905 := rfl
  have hBridge22 : (q11EdgeS000G020082P04LogY * q11EdgeS000G020082P04LogH0) = N3.frac (-1951733824415375210498526155871329247503114233404359605160423473440864575994705025717750772440552391097192620913463900763076010092552604) (10346016740122676794513693903863431773019509173623056331884025350309100028313841377638130370329430371687614012293309140054936609694777715) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (10346016740122676794513693903863431773019509173623056331884025350309100028313841377638130370329430371687614012293309140054936609694777715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10346016740122676794513693903863431773019509173623056331884025350309100028313841377638130370329430371687614012293309140054936609694777715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-1951733824415375210498526155871329247503114233404359605160423473440864575994705025717750772440552391097192620913463900763076010092552604 : Int) * (10346016740122676794513693903863431773019509173623056331884025350309100028313841377638130370329430371687614012293309140054936609694777715 : Int) = (-3903467648830750420997052311742658495006228466808719210320846946881729151989410051435501544881104782194385241826927801526152020185105208 : Int) * 1 * 10346016740122676794513693903863431773019509173623056331884025350309100028313841377638130370329430371687614012293309140054936609694777715 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G020082P04LogY * q11EdgeS000G020082P04LogH0)) = N3.frac (-3903467648830750420997052311742658495006228466808719210320846946881729151989410051435501544881104782194385241826927801526152020185105208) (10346016740122676794513693903863431773019509173623056331884025350309100028313841377638130370329430371687614012293309140054936609694777715) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1853464264203 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1643654768971148383962694825605583044872408252404582858272981018397753320222329183636958271271933619992237512171190641876451807853063306338067140241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3046455376974861494817348690342087382153250493559685272874077394579977463654179600720528529740049319903970711067991120019977029274767118221463998455997477092923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (345558991349 : Int) * (2899121202238382664198430337938787263236609841691463778430723721304295056723377383290570078991692681037059388792936108710038213192341638801 : Int) * (3046455376974861494817348690342087382153250493559685272874077394579977463654179600720528529740049319903970711067991120019977029274767118221463998455997477092923 : Int) = (1001817398443995754493496961167168534388331046025148791337889311205999982502817029478568363079568577809351821680297436342041818461991802035487241732549 : Int) * 1853464264203 * 1643654768971148383962694825605583044872408252404582858272981018397753320222329183636958271271933619992237512171190641876451807853063306338067140241 := rfl
  have hBridge32 : ((-q11EdgeS000G020082P04LogY) * q11EdgeS000G020082P04LogP6) = N3.frac (1001817398443995754493496961167168534388331046025148791337889311205999982502817029478568363079568577809351821680297436342041818461991802035487241732549) (3046455376974861494817348690342087382153250493559685272874077394579977463654179600720528529740049319903970711067991120019977029274767118221463998455997477092923) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1853464264203 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1853464264203 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3435329778677568187225209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-345558991349 : Int) * (-345558991349 : Int) * (3435329778677568187225209 : Int) = (119411016502138256839801 : Int) * 1853464264203 * 1853464264203 := rfl
  have hBridge37 : (q11EdgeS000G020082P04LogY * q11EdgeS000G020082P04LogY) = N3.frac (119411016502138256839801) (3435329778677568187225209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G020082P04LogY ^ 2) = (q11EdgeS000G020082P04LogY * q11EdgeS000G020082P04LogY) := pow_two q11EdgeS000G020082P04LogY
  have hBridge39 : (q11EdgeS000G020082P04LogY ^ 2) = N3.frac (119411016502138256839801) (3435329778677568187225209) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3435329778677568187225209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3435329778677568187225209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3435329778677568187225209 - (119411016502138256839801 : Int) * 1) * (3435329778677568187225209 : Int) = (3315918762175429930385408 : Int) * 1 * 3435329778677568187225209 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G020082P04LogY ^ 2)) = N3.frac (3315918762175429930385408) (3435329778677568187225209) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (3046455376974861494817348690342087382153250493559685272874077394579977463654179600720528529740049319903970711067991120019977029274767118221463998455997477092923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3435329778677568187225209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (2940561516201759699520796852828326287898151842838450905921379320924264586854483473166648163674277832353324185987751968569365512968490451419840629838050414821376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3315918762175429930385408 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1001817398443995754493496961167168534388331046025148791337889311205999982502817029478568363079568577809351821680297436342041818461991802035487241732549 : Int) * 3435329778677568187225209 * (2940561516201759699520796852828326287898151842838450905921379320924264586854483473166648163674277832353324185987751968569365512968490451419840629838050414821376 : Int) = (1001817398443995754493496961167168534388331046025148791337889311205999982502817029478568363079568577809351821680297436342041818461991802035487241732549 : Int) * 3046455376974861494817348690342087382153250493559685272874077394579977463654179600720528529740049319903970711067991120019977029274767118221463998455997477092923 * (3315918762175429930385408 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G020082P04LogY) * q11EdgeS000G020082P04LogP6) / ((1 : Rat) - (q11EdgeS000G020082P04LogY ^ 2))) = N3.frac (1001817398443995754493496961167168534388331046025148791337889311205999982502817029478568363079568577809351821680297436342041818461991802035487241732549) (2940561516201759699520796852828326287898151842838450905921379320924264586854483473166648163674277832353324185987751968569365512968490451419840629838050414821376) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (2940561516201759699520796852828326287898151842838450905921379320924264586854483473166648163674277832353324185987751968569365512968490451419840629838050414821376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1470280758100879849760398426414163143949075921419225452960689660462132293427241736583324081837138916176662092993875984284682756484245225709920314919025207410688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (1001817398443995754493496961167168534388331046025148791337889311205999982502817029478568363079568577809351821680297436342041818461991802035487241732549 : Int) * (1470280758100879849760398426414163143949075921419225452960689660462132293427241736583324081837138916176662092993875984284682756484245225709920314919025207410688 : Int) = (1001817398443995754493496961167168534388331046025148791337889311205999982502817029478568363079568577809351821680297436342041818461991802035487241732549 : Int) * 1 * 2940561516201759699520796852828326287898151842838450905921379320924264586854483473166648163674277832353324185987751968569365512968490451419840629838050414821376 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G020082P04LogY) * q11EdgeS000G020082P04LogP6) / ((1 : Rat) - (q11EdgeS000G020082P04LogY ^ 2)))) = N3.frac (1001817398443995754493496961167168534388331046025148791337889311205999982502817029478568363079568577809351821680297436342041818461991802035487241732549) (1470280758100879849760398426414163143949075921419225452960689660462132293427241736583324081837138916176662092993875984284682756484245225709920314919025207410688) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS000G020082P04LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS000G020082P04LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS000G020082P04LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G020082P04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((188488159107 : Int) * 1099511627776 - (753952636427 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS000G020082P04LogUp - q11EdgeS000G020082P04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (753952636427 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (753952636427 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (753952636427 : Int) = (1 : Int) * 1099511627776 * (753952636427 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G020082P04LogUp - q11EdgeS000G020082P04LogDown) / q11EdgeS000G020082P04LogDown) = N3.frac (1) (753952636427) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (10346016740122676794513693903863431773019509173623056331884025350309100028313841377638130370329430371687614012293309140054936609694777715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1470280758100879849760398426414163143949075921419225452960689660462132293427241736583324081837138916176662092993875984284682756484245225709920314919025207410688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (51459826533530794741613944924495710038217657249672890853624138116174630269953460780416342864299862066183173254785659449963896476948582899847211022165882259374080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-3903467648830750420997052311742658495006228466808719210320846946881729151989410051435501544881104782194385241826927801526152020185105208 : Int) * 1470280758100879849760398426414163143949075921419225452960689660462132293427241736583324081837138916176662092993875984284682756484245225709920314919025207410688 - (1001817398443995754493496961167168534388331046025148791337889311205999982502817029478568363079568577809351821680297436342041818461991802035487241732549 : Int) * 10346016740122676794513693903863431773019509173623056331884025350309100028313841377638130370329430371687614012293309140054936609694777715) * (51459826533530794741613944924495710038217657249672890853624138116174630269953460780416342864299862066183173254785659449963896476948582899847211022165882259374080 : Int) = (-19415372456517655557669244349782142883142130166251319855028720496257524993601319675172525492688594794589885329480883961554436813493682252697916002458418162646511 : Int) * 10346016740122676794513693903863431773019509173623056331884025350309100028313841377638130370329430371687614012293309140054936609694777715 * 1470280758100879849760398426414163143949075921419225452960689660462132293427241736583324081837138916176662092993875984284682756484245225709920314919025207410688 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G020082P04LogY * q11EdgeS000G020082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS000G020082P04LogY) * q11EdgeS000G020082P04LogP6) / ((1 : Rat) - (q11EdgeS000G020082P04LogY ^ 2))))) = N3.frac (-19415372456517655557669244349782142883142130166251319855028720496257524993601319675172525492688594794589885329480883961554436813493682252697916002458418162646511) (51459826533530794741613944924495710038217657249672890853624138116174630269953460780416342864299862066183173254785659449963896476948582899847211022165882259374080) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G020082P04LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (51459826533530794741613944924495710038217657249672890853624138116174630269953460780416342864299862066183173254785659449963896476948582899847211022165882259374080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (4907591489174918626939196102571078304120794033973015866625226794831717516894670560876497541837679106348340344885412163730992934889658250794144727913463808000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-19415372456517655557669244349782142883142130166251319855028720496257524993601319675172525492688594794589885329480883961554436813493682252697916002458418162646511 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 51459826533530794741613944924495710038217657249672890853624138116174630269953460780416342864299862066183173254785659449963896476948582899847211022165882259374080) * (4907591489174918626939196102571078304120794033973015866625226794831717516894670560876497541837679106348340344885412163730992934889658250794144727913463808000000000000000000000 : Int) = (4951772202598935419146911580140949220700443902155029158398426810855413844230950750830572008292861569881981572720530939437004584271703368747766343975946692811028366912920050497 : Int) * 51459826533530794741613944924495710038217657249672890853624138116174630269953460780416342864299862066183173254785659449963896476948582899847211022165882259374080 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G020082P04LogY * q11EdgeS000G020082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS000G020082P04LogY) * q11EdgeS000G020082P04LogP6) / ((1 : Rat) - (q11EdgeS000G020082P04LogY ^ 2))))) + ((q11EdgeS000G020082P04LogK : Rat) * L2.lo)) = N3.frac (4951772202598935419146911580140949220700443902155029158398426810855413844230950750830572008292861569881981572720530939437004584271703368747766343975946692811028366912920050497) (4907591489174918626939196102571078304120794033973015866625226794831717516894670560876497541837679106348340344885412163730992934889658250794144727913463808000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (10346016740122676794513693903863431773019509173623056331884025350309100028313841377638130370329430371687614012293309140054936609694777715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1470280758100879849760398426414163143949075921419225452960689660462132293427241736583324081837138916176662092993875984284682756484245225709920314919025207410688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (51459826533530794741613944924495710038217657249672890853624138116174630269953460780416342864299862066183173254785659449963896476948582899847211022165882259374080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-3903467648830750420997052311742658495006228466808719210320846946881729151989410051435501544881104782194385241826927801526152020185105208 : Int) * 1470280758100879849760398426414163143949075921419225452960689660462132293427241736583324081837138916176662092993875984284682756484245225709920314919025207410688 + (1001817398443995754493496961167168534388331046025148791337889311205999982502817029478568363079568577809351821680297436342041818461991802035487241732549 : Int) * 10346016740122676794513693903863431773019509173623056331884025350309100028313841377638130370329430371687614012293309140054936609694777715) * (51459826533530794741613944924495710038217657249672890853624138116174630269953460780416342864299862066183173254785659449963896476948582899847211022165882259374080 : Int) = (-19415372386390437666589541535237355601440332759068146633268305102605273209181320899975333429188809379020084882826256443933616269550754960358489859974311241368081 : Int) * 10346016740122676794513693903863431773019509173623056331884025350309100028313841377638130370329430371687614012293309140054936609694777715 * 1470280758100879849760398426414163143949075921419225452960689660462132293427241736583324081837138916176662092993875984284682756484245225709920314919025207410688 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G020082P04LogY * q11EdgeS000G020082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G020082P04LogY) * q11EdgeS000G020082P04LogP6) / ((1 : Rat) - (q11EdgeS000G020082P04LogY ^ 2))))) = N3.frac (-19415372386390437666589541535237355601440332759068146633268305102605273209181320899975333429188809379020084882826256443933616269550754960358489859974311241368081) (51459826533530794741613944924495710038217657249672890853624138116174630269953460780416342864299862066183173254785659449963896476948582899847211022165882259374080) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (51459826533530794741613944924495710038217657249672890853624138116174630269953460780416342864299862066183173254785659449963896476948582899847211022165882259374080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (753952636427 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (51459826533530794741613944924495710038217657249672890853624138116174630269953460780416342864299862066183173254785659449963896476948582899847211022165882259374080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-19415372386390437666589541535237355601440332759068146633268305102605273209181320899975333429188809379020084882826256443933616269550754960358489859974311241368081 : Int) * 753952636427 + (1 : Int) * 51459826533530794741613944924495710038217657249672890853624138116174630269953460780416342864299862066183173254785659449963896476948582899847211022165882259374080) * (51459826533530794741613944924495710038217657249672890853624138116174630269953460780416342864299862066183173254785659449963896476948582899847211022165882259374080 : Int) = (-19415372386322184272347961358043759040736975819524421443527735994979789518770703256794071672658499200721487600738257836812611052706742667675749861006634402497041 : Int) * 51459826533530794741613944924495710038217657249672890853624138116174630269953460780416342864299862066183173254785659449963896476948582899847211022165882259374080 * 753952636427 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G020082P04LogY * q11EdgeS000G020082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G020082P04LogY) * q11EdgeS000G020082P04LogP6) / ((1 : Rat) - (q11EdgeS000G020082P04LogY ^ 2))))) + ((q11EdgeS000G020082P04LogUp - q11EdgeS000G020082P04LogDown) / q11EdgeS000G020082P04LogDown)) = N3.frac (-19415372386322184272347961358043759040736975819524421443527735994979789518770703256794071672658499200721487600738257836812611052706742667675749861006634402497041) (51459826533530794741613944924495710038217657249672890853624138116174630269953460780416342864299862066183173254785659449963896476948582899847211022165882259374080) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G020082P04LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (51459826533530794741613944924495710038217657249672890853624138116174630269953460780416342864299862066183173254785659449963896476948582899847211022165882259374080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (4907591489174918626939196102571078304120794033973015866625226794831717516894670560876497541837679106348340344885412163730992934889658250794144727913463808000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-19415372386322184272347961358043759040736975819524421443527735994979789518770703256794071672658499200721487600738257836812611052706742667675749861006634402497041 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 51459826533530794741613944924495710038217657249672890853624138116174630269953460780416342864299862066183173254785659449963896476948582899847211022165882259374080) * (4907591489174918626939196102571078304120794033973015866625226794831717516894670560876497541837679106348340344885412163730992934889658250794144727913463808000000000000000000000 : Int) = (4951772209293297228441059323824329865678812874606800878481417439648851921827411540950773412918754448932163001102567706335559587180077287655131564465990421253140757626071196863 : Int) * 51459826533530794741613944924495710038217657249672890853624138116174630269953460780416342864299862066183173254785659449963896476948582899847211022165882259374080 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G020082P04LogY * q11EdgeS000G020082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G020082P04LogY) * q11EdgeS000G020082P04LogP6) / ((1 : Rat) - (q11EdgeS000G020082P04LogY ^ 2))))) + ((q11EdgeS000G020082P04LogUp - q11EdgeS000G020082P04LogDown) / q11EdgeS000G020082P04LogDown)) + ((q11EdgeS000G020082P04LogK : Rat) * L2.hi)) = N3.frac (4951772209293297228441059323824329865678812874606800878481417439648851921827411540950773412918754448932163001102567706335559587180077287655131564465990421253140757626071196863) (4907591489174918626939196102571078304120794033973015866625226794831717516894670560876497541837679106348340344885412163730992934889658250794144727913463808000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (4907591489174918626939196102571078304120794033973015866625226794831717516894670560876497541837679106348340344885412163730992934889658250794144727913463808000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1109410008323 : Int) * 4907591489174918626939196102571078304120794033973015866625226794831717516894670560876497541837679106348340344885412163730992934889658250794144727913463808000000000000000000000 ≤ (4951772202598935419146911580140949220700443902155029158398426810855413844230950750830572008292861569881981572720530939437004584271703368747766343975946692811028366912920050497 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4073902075460308595610210092368915316877106905293687585218199049997006869473396758036977533056871077825690909265072833164781327921615674959026346218362884935704767304587804672 rfl
  have hInt115 : (4951772202598935419146911580140949220700443902155029158398426810855413844230950750830572008292861569881981572720530939437004584271703368747766343975946692811028366912920050497 : Int) * 1099511627776 < ((1109410008323 : Int)+1) * 4907591489174918626939196102571078304120794033973015866625226794831717516894670560876497541837679106348340344885412163730992934889658250794144727913463808000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 833689413714610031328986010202162987243687128679328281407027744834710647421273802839520008780808028522649435620339330566211606968042575835118381695100923064295232695412195327 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G020082P04LogY * q11EdgeS000G020082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS000G020082P04LogY) * q11EdgeS000G020082P04LogP6) / ((1 : Rat) - (q11EdgeS000G020082P04LogY ^ 2))))) + ((q11EdgeS000G020082P04LogK : Rat) * L2.lo))) = N3.frac (1109410008323) 1099511627776 := root129_rdn_cert (1109410008323 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (4907591489174918626939196102571078304120794033973015866625226794831717516894670560876497541837679106348340344885412163730992934889658250794144727913463808000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1109410009824 : Int)-1) * 4907591489174918626939196102571078304120794033973015866625226794831717516894670560876497541837679106348340344885412163730992934889658250794144727913463808000000000000000000000 < (4951772209293297228441059323824329865678812874606800878481417439648851921827411540950773412918754448932163001102567706335559587180077287655131564465990421253140757626071196863 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3215318171579239434767531154530688345666081549382343722204882367965532529089300544467760538410282663773185152057313546730000752535596420079062736829754185891427198505674866687 rfl
  have hInt119 : (4951772209293297228441059323824329865678812874606800878481417439648851921827411540950773412918754448932163001102567706335559587180077287655131564465990421253140757626071196863 : Int) * 1099511627776 ≤ (1109410009824 : Int) * 4907591489174918626939196102571078304120794033973015866625226794831717516894670560876497541837679106348340344885412163730992934889658250794144727913463808000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1692273317595679192171664948040389958454712484590672144420344426866184987805370016408737003427396442575155192828098617000992182354061830715081991083709622108572801494325133312 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G020082P04LogY * q11EdgeS000G020082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G020082P04LogY) * q11EdgeS000G020082P04LogP6) / ((1 : Rat) - (q11EdgeS000G020082P04LogY ^ 2))))) + ((q11EdgeS000G020082P04LogUp - q11EdgeS000G020082P04LogDown) / q11EdgeS000G020082P04LogDown)) + ((q11EdgeS000G020082P04LogK : Rat) * L2.hi))) = N3.frac (1109410009824) 1099511627776 := root129_rup_cert (1109410009824 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G020082P04LogPositive.lo = N3.frac (1109410008323) (1099511627776) := rfl
  have hBridge122 : q11EdgeS000G020082P04LogPositive.hi = N3.frac (34669062807) (34359738368) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1109410008323 : Int) * 1099511627776 = (1109410008323 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G020082P04LogY * q11EdgeS000G020082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS000G020082P04LogY) * q11EdgeS000G020082P04LogP6) / ((1 : Rat) - (q11EdgeS000G020082P04LogY ^ 2))))) + ((q11EdgeS000G020082P04LogK : Rat) * L2.lo))) = q11EdgeS000G020082P04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1109410009824 : Int) * 34359738368 = (34669062807 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G020082P04LogY * q11EdgeS000G020082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G020082P04LogY) * q11EdgeS000G020082P04LogP6) / ((1 : Rat) - (q11EdgeS000G020082P04LogY ^ 2))))) + ((q11EdgeS000G020082P04LogUp - q11EdgeS000G020082P04LogDown) / q11EdgeS000G020082P04LogDown)) + ((q11EdgeS000G020082P04LogK : Rat) * L2.hi))) = q11EdgeS000G020082P04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G020082P04LogValue : QI := ⟨((1109410008323 : Rat) / 1099511627776), ((34669062807 : Rat) / 34359738368)⟩
theorem q11EdgeS000G020082P04LogValue_exact : logI q11EdgeS000G020082P04LogArgument = q11EdgeS000G020082P04LogValue := by
  refine q11LogI082_exact q11EdgeS000G020082P04LogArgument q11EdgeS000G020082P04LogK q11EdgeS000G020082P04LogPositive q11EdgeS000G020082P04LogValue q11EdgeS000G020082P04LogK_exact q11EdgeS000G020082P04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G020082P04LogArgument = N3.frac (68605507451689506092291022286869136038720601) (25012364679160488783694082801601540025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25012364679160488783694082801601540025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25012364679160488783694082801601540024999999 rfl
  have hInt7 : (0 : Int) * 25012364679160488783694082801601540025000000 < (68605507451689506092291022286869136038720601 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 68605507451689506092291022286869136038720600 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G020082P04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G020082P04LogPositive.lo = N3.frac (1109410008323) (1099511627776) := rfl
  have hBridge10 : q11EdgeS000G020082P04LogPositive.hi = N3.frac (34669062807) (34359738368) := rfl
  have hBridge11 : q11EdgeS000G020082P04LogValue.lo = N3.frac (1109410008323) (1099511627776) := rfl
  have hBridge12 : q11EdgeS000G020082P04LogValue.hi = N3.frac (34669062807) (34359738368) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1109410008323 : Int) * 1099511627776 = (1109410008323 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS000G020082P04LogPositive.lo = q11EdgeS000G020082P04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (34669062807 : Int) * 34359738368 = (34669062807 : Int) * 34359738368 := rfl
  have hBridge20 : q11EdgeS000G020082P04LogPositive.hi = q11EdgeS000G020082P04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G020082P04AtanMagnitude : Rat := ((8280887069175287684699 : Rat) / 180046658550000000000)
def q11EdgeS000G020082P04AtanReduced : Rat := ((180046658550000000000 : Rat) / 8280887069175287684699)
def q11EdgeS000G020082P04AtanRatio : Rat := ((180046658550000000000 : Rat) / 8280887069175287684699)
def q11EdgeS000G020082P04AtanDown : Rat := ((23906061387 : Rat) / 1099511627776)
def q11EdgeS000G020082P04AtanUp : Rat := ((5976515347 : Rat) / 274877906944)
def q11EdgeS000G020082P04AtanIndex : Nat := 0
theorem q11EdgeS000G020082P04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G020082P04AtanArgument = q11EdgeS000G020082P04AtanMagnitude := by
  have hBridge1 : q11EdgeS000G020082P04AtanArgument = N3.frac (8280887069175287684699) (180046658550000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (180046658550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 180046658549999999999 rfl
  have hInt5 : (0 : Int) * 180046658550000000000 ≤ (8280887069175287684699 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8280887069175287684699 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G020082P04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G020082P04AtanMagnitude = N3.frac (8280887069175287684699) (180046658550000000000) := rfl
  have hInt8 : (180046658550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (180046658550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (8280887069175287684699 : Int) * 180046658550000000000 = (8280887069175287684699 : Int) * 180046658550000000000 := rfl
  have hBridge11 : q11EdgeS000G020082P04AtanArgument = q11EdgeS000G020082P04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G020082P04AtanReduced_exact : q11AtanPArg082 q11EdgeS000G020082P04AtanMagnitude = q11EdgeS000G020082P04AtanReduced := by
  have hBridge1 : q11EdgeS000G020082P04AtanMagnitude = N3.frac (8280887069175287684699) (180046658550000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (180046658550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 180046658549999999999 rfl
  have hInt5 : (1 : Int) * 180046658550000000000 < (8280887069175287684699 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8100840410625287684698 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G020082P04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (180046658550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (8280887069175287684699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (8280887069175287684699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 180046658550000000000 * (8280887069175287684699 : Int) = (180046658550000000000 : Int) * 1 * (8280887069175287684699 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G020082P04AtanMagnitude) = N3.frac (180046658550000000000) (8280887069175287684699) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G020082P04AtanReduced = N3.frac (180046658550000000000) (8280887069175287684699) := rfl
  have hInt14 : (8280887069175287684699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (8280887069175287684699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (180046658550000000000 : Int) * 8280887069175287684699 = (180046658550000000000 : Int) * 8280887069175287684699 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G020082P04AtanMagnitude) = q11EdgeS000G020082P04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G020082P04AtanIndex_exact : atIdx q11EdgeS000G020082P04AtanReduced = q11EdgeS000G020082P04AtanIndex := by
  have hBridge1 : q11EdgeS000G020082P04AtanReduced = N3.frac (180046658550000000000) (8280887069175287684699) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8280887069175287684699 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8280887069175287684698 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (180046658550000000000 : Int) * 8 < (1 : Int) * 8280887069175287684699 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6840513800775287684698 rfl
  have hBridge13 : q11EdgeS000G020082P04AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G020082P04AtanIndex]
theorem q11EdgeS000G020082P04AtanRatio_exact : (q11EdgeS000G020082P04AtanReduced - (q11EdgeS000G020082P04AtanIndex : Rat) / 4) / (1 + q11EdgeS000G020082P04AtanReduced * ((q11EdgeS000G020082P04AtanIndex : Rat) / 4)) = q11EdgeS000G020082P04AtanRatio := by
  have hBridge1 : q11EdgeS000G020082P04AtanReduced = N3.frac (180046658550000000000) (8280887069175287684699) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G020082P04AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G020082P04AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G020082P04AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G020082P04AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (8280887069175287684699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8280887069175287684699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((180046658550000000000 : Int) * 1 - (0 : Int) * 8280887069175287684699) * (8280887069175287684699 : Int) = (180046658550000000000 : Int) * 8280887069175287684699 * 1 := rfl
  have hBridge16 : (q11EdgeS000G020082P04AtanReduced - ((q11EdgeS000G020082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (180046658550000000000) (8280887069175287684699) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (8280887069175287684699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (180046658550000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 8280887069175287684699 * 1 := rfl
  have hBridge22 : (q11EdgeS000G020082P04AtanReduced * ((q11EdgeS000G020082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G020082P04AtanReduced * ((q11EdgeS000G020082P04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (8280887069175287684699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8280887069175287684699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (180046658550000000000 : Int) * 1 * (8280887069175287684699 : Int) = (180046658550000000000 : Int) * 8280887069175287684699 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G020082P04AtanReduced - ((q11EdgeS000G020082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G020082P04AtanReduced * ((q11EdgeS000G020082P04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (180046658550000000000) (8280887069175287684699) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G020082P04AtanRatio = N3.frac (180046658550000000000) (8280887069175287684699) := rfl
  have hInt35 : (8280887069175287684699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (8280887069175287684699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (180046658550000000000 : Int) * 8280887069175287684699 = (180046658550000000000 : Int) * 8280887069175287684699 := rfl
  have hBridge38 : ((q11EdgeS000G020082P04AtanReduced - ((q11EdgeS000G020082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G020082P04AtanReduced * ((q11EdgeS000G020082P04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G020082P04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G020082P04AtanDown_exact : rdn q11EdgeS000G020082P04AtanRatio = q11EdgeS000G020082P04AtanDown := by
  have hBridge1 : q11EdgeS000G020082P04AtanRatio = N3.frac (180046658550000000000) (8280887069175287684699) := rfl
  have hInt2 : 0 < (8280887069175287684699 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (23906061387 : Int) * 8280887069175287684699 ≤ (180046658550000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3421225031000605382487 rfl
  have hInt4 : (180046658550000000000 : Int) * 1099511627776 < ((23906061387 : Int)+1) * 8280887069175287684699 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4859662038174682302211 rfl
  have hBridge5 : (rdn q11EdgeS000G020082P04AtanRatio) = N3.frac (23906061387) 1099511627776 := root129_rdn_cert (23906061387 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G020082P04AtanDown = N3.frac (23906061387) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (23906061387 : Int) * 1099511627776 = (23906061387 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G020082P04AtanRatio) = q11EdgeS000G020082P04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G020082P04AtanUp_exact : rup q11EdgeS000G020082P04AtanRatio = q11EdgeS000G020082P04AtanUp := by
  have hBridge1 : q11EdgeS000G020082P04AtanRatio = N3.frac (180046658550000000000) (8280887069175287684699) := rfl
  have hInt2 : 0 < (8280887069175287684699 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((23906061388 : Int)-1) * 8280887069175287684699 < (180046658550000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3421225031000605382486 rfl
  have hInt4 : (180046658550000000000 : Int) * 1099511627776 ≤ (23906061388 : Int) * 8280887069175287684699 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4859662038174682302212 rfl
  have hBridge5 : (rup q11EdgeS000G020082P04AtanRatio) = N3.frac (23906061388) 1099511627776 := root129_rup_cert (23906061388 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G020082P04AtanUp = N3.frac (5976515347) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (23906061388 : Int) * 274877906944 = (5976515347 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G020082P04AtanRatio) = q11EdgeS000G020082P04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G020082P04AtanH0 : Rat := ((994009588916695918473095432262837736401702876188845332376709419327193062049504442531366638433913112085015221056344435046357 : Rat) / (385 * 2 ^ 400))
def q11EdgeS000G020082P04AtanH1 : Rat := ((822121834690276222740554931065510167320623038010071201356138445899606076597518784353882892810178761 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS000G020082P04AtanH2 : Rat := ((136001302240382866050321489169839623513181521812867791791349228748926435557 : Rat) / (385 * 2 ^ 240))
def q11EdgeS000G020082P04AtanH3 : Rat := ((16070609256496995279075550262184917071621097817431 : Rat) / (77 * 2 ^ 160))
def q11EdgeS000G020082P04AtanH4 : Rat := ((13293040517821569810494015 : Rat) / (99 * 2 ^ 80))
def q11EdgeS000G020082P04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G020082P04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G020082P04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G020082P04AtanP1 : Rat := ((571499771039012363769 : Rat) / (1 * 2 ^ 80))
def q11EdgeS000G020082P04AtanP2 : Rat := ((326611988297643554921826358324844783885361 : Rat) / (1 * 2 ^ 160))
def q11EdgeS000G020082P04AtanP3 : Rat := ((186658676530699877176233728094521357849849687931728892525885609 : Rat) / (1 * 2 ^ 240))
def q11EdgeS000G020082P04AtanP4 : Rat := ((106675390899740050465401468753058073087588651465782685420190973908002893627190100321 : Rat) / (1 * 2 ^ 320))
def q11EdgeS000G020082P04AtanP5 : Rat := ((60964961474698581955486313871731004166879365633368816523423449544604811666825898133407078554038455669849 : Rat) / (1 * 2 ^ 400))
def q11EdgeS000G020082P04AtanP6 : Rat := ((34841461524192449135799172340204283697036483984369501195306458905924517675948069384205420010982603580422061861186129753300881 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS000G020082P04AtanH6_exact : hsum (-q11EdgeS000G020082P04AtanDown ^ 2) 6 0 = q11EdgeS000G020082P04AtanH6 := by
  have hBridge1 : q11EdgeS000G020082P04AtanDown = N3.frac (23906061387) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (23906061387 : Int) * (23906061387 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (571499771039012363769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G020082P04AtanDown * q11EdgeS000G020082P04AtanDown) = N3.frac (571499771039012363769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G020082P04AtanDown ^ 2) = (q11EdgeS000G020082P04AtanDown * q11EdgeS000G020082P04AtanDown) := pow_two q11EdgeS000G020082P04AtanDown
  have hBridge8 : (q11EdgeS000G020082P04AtanDown ^ 2) = N3.frac (571499771039012363769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G020082P04AtanDown ^ 2)) = N3.frac (-571499771039012363769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (571499771039012363769) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G020082P04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G020082P04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G020082P04AtanH5_exact : hsum (-q11EdgeS000G020082P04AtanDown ^ 2) 5 1 = q11EdgeS000G020082P04AtanH5 := by
  have hBridge1 : q11EdgeS000G020082P04AtanDown = N3.frac (23906061387) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (23906061387 : Int) * (23906061387 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (571499771039012363769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G020082P04AtanDown * q11EdgeS000G020082P04AtanDown) = N3.frac (571499771039012363769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G020082P04AtanDown ^ 2) = (q11EdgeS000G020082P04AtanDown * q11EdgeS000G020082P04AtanDown) := pow_two q11EdgeS000G020082P04AtanDown
  have hBridge8 : (q11EdgeS000G020082P04AtanDown ^ 2) = N3.frac (571499771039012363769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G020082P04AtanDown ^ 2)) = N3.frac (-571499771039012363769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (571499771039012363769) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G020082P04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G020082P04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-571499771039012363769 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G020082P04AtanDown ^ 2)) * q11EdgeS000G020082P04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G020082P04AtanDown ^ 2)) * q11EdgeS000G020082P04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G020082P04AtanDown ^ 2)) * q11EdgeS000G020082P04AtanH6)) = q11EdgeS000G020082P04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G020082P04AtanDown ^ 2) 5 0 q11EdgeS000G020082P04AtanH6 q11EdgeS000G020082P04AtanH5 q11EdgeS000G020082P04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_df142c41b3b6f3cb : q11EdgeS000G020082P04AtanH4 = N3.frac (13293040517821569810494015) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G020082P04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G020082P04AtanH4_exact : hsum (-q11EdgeS000G020082P04AtanDown ^ 2) 4 2 = q11EdgeS000G020082P04AtanH4 := by
  have hBridge1 : q11EdgeS000G020082P04AtanDown = N3.frac (23906061387) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (23906061387 : Int) * (23906061387 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (571499771039012363769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G020082P04AtanDown * q11EdgeS000G020082P04AtanDown) = N3.frac (571499771039012363769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G020082P04AtanDown ^ 2) = (q11EdgeS000G020082P04AtanDown * q11EdgeS000G020082P04AtanDown) := pow_two q11EdgeS000G020082P04AtanDown
  have hBridge8 : (q11EdgeS000G020082P04AtanDown ^ 2) = N3.frac (571499771039012363769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G020082P04AtanDown ^ 2)) = N3.frac (-571499771039012363769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (571499771039012363769) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G020082P04AtanH4 = N3.frac (13293040517821569810494015) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_df142c41b3b6f3cb
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G020082P04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-571499771039012363769 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-571499771039012363769 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G020082P04AtanDown ^ 2)) * q11EdgeS000G020082P04AtanH5) = N3.frac (-571499771039012363769) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-571499771039012363769 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13293040517821569810494015 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G020082P04AtanDown ^ 2)) * q11EdgeS000G020082P04AtanH5)) = N3.frac (13293040517821569810494015) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13293040517821569810494015 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13293040517821569810494015 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G020082P04AtanDown ^ 2)) * q11EdgeS000G020082P04AtanH5)) = q11EdgeS000G020082P04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G020082P04AtanDown ^ 2) 4 1 q11EdgeS000G020082P04AtanH5 q11EdgeS000G020082P04AtanH4 q11EdgeS000G020082P04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_5a58b5a40e49b058 : q11EdgeS000G020082P04AtanH3 = N3.frac (16070609256496995279075550262184917071621097817431) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G020082P04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G020082P04AtanH3_exact : hsum (-q11EdgeS000G020082P04AtanDown ^ 2) 3 3 = q11EdgeS000G020082P04AtanH3 := by
  have hBridge1 : q11EdgeS000G020082P04AtanDown = N3.frac (23906061387) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (23906061387 : Int) * (23906061387 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (571499771039012363769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G020082P04AtanDown * q11EdgeS000G020082P04AtanDown) = N3.frac (571499771039012363769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G020082P04AtanDown ^ 2) = (q11EdgeS000G020082P04AtanDown * q11EdgeS000G020082P04AtanDown) := pow_two q11EdgeS000G020082P04AtanDown
  have hBridge8 : (q11EdgeS000G020082P04AtanDown ^ 2) = N3.frac (571499771039012363769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G020082P04AtanDown ^ 2)) = N3.frac (-571499771039012363769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (571499771039012363769) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G020082P04AtanH3 = N3.frac (16070609256496995279075550262184917071621097817431) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_5a58b5a40e49b058
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G020082P04AtanH4 = N3.frac (13293040517821569810494015) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_df142c41b3b6f3cb
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-571499771039012363769 : Int) * (13293040517821569810494015 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-844107734705260166426128242028020656308593615 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G020082P04AtanDown ^ 2)) * q11EdgeS000G020082P04AtanH4) = N3.frac (-844107734705260166426128242028020656308593615) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-844107734705260166426128242028020656308593615 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16070609256496995279075550262184917071621097817431 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G020082P04AtanDown ^ 2)) * q11EdgeS000G020082P04AtanH4)) = N3.frac (16070609256496995279075550262184917071621097817431) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16070609256496995279075550262184917071621097817431 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16070609256496995279075550262184917071621097817431 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G020082P04AtanDown ^ 2)) * q11EdgeS000G020082P04AtanH4)) = q11EdgeS000G020082P04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G020082P04AtanDown ^ 2) 3 2 q11EdgeS000G020082P04AtanH4 q11EdgeS000G020082P04AtanH3 q11EdgeS000G020082P04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_ca633c8cb73f24ac : q11EdgeS000G020082P04AtanH2 = N3.frac (136001302240382866050321489169839623513181521812867791791349228748926435557) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G020082P04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G020082P04AtanH2_exact : hsum (-q11EdgeS000G020082P04AtanDown ^ 2) 2 4 = q11EdgeS000G020082P04AtanH2 := by
  have hBridge1 : q11EdgeS000G020082P04AtanDown = N3.frac (23906061387) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (23906061387 : Int) * (23906061387 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (571499771039012363769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G020082P04AtanDown * q11EdgeS000G020082P04AtanDown) = N3.frac (571499771039012363769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G020082P04AtanDown ^ 2) = (q11EdgeS000G020082P04AtanDown * q11EdgeS000G020082P04AtanDown) := pow_two q11EdgeS000G020082P04AtanDown
  have hBridge8 : (q11EdgeS000G020082P04AtanDown ^ 2) = N3.frac (571499771039012363769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G020082P04AtanDown ^ 2)) = N3.frac (-571499771039012363769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (571499771039012363769) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G020082P04AtanH2 = N3.frac (136001302240382866050321489169839623513181521812867791791349228748926435557) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_ca633c8cb73f24ac
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G020082P04AtanH3 = N3.frac (16070609256496995279075550262184917071621097817431) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_5a58b5a40e49b058
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-571499771039012363769 : Int) * (16070609256496995279075550262184917071621097817431 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-9184349510545465518483677473020441106947649310973596802889750121057439 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G020082P04AtanDown ^ 2)) * q11EdgeS000G020082P04AtanH3) = N3.frac (-9184349510545465518483677473020441106947649310973596802889750121057439) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-9184349510545465518483677473020441106947649310973596802889750121057439 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (136001302240382866050321489169839623513181521812867791791349228748926435557 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G020082P04AtanDown ^ 2)) * q11EdgeS000G020082P04AtanH3)) = N3.frac (136001302240382866050321489169839623513181521812867791791349228748926435557) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (136001302240382866050321489169839623513181521812867791791349228748926435557 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (136001302240382866050321489169839623513181521812867791791349228748926435557 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G020082P04AtanDown ^ 2)) * q11EdgeS000G020082P04AtanH3)) = q11EdgeS000G020082P04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G020082P04AtanDown ^ 2) 2 3 q11EdgeS000G020082P04AtanH3 q11EdgeS000G020082P04AtanH2 q11EdgeS000G020082P04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_bc99cc0650763262 : q11EdgeS000G020082P04AtanH1 = N3.frac (822121834690276222740554931065510167320623038010071201356138445899606076597518784353882892810178761) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G020082P04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G020082P04AtanH1_exact : hsum (-q11EdgeS000G020082P04AtanDown ^ 2) 1 5 = q11EdgeS000G020082P04AtanH1 := by
  have hBridge1 : q11EdgeS000G020082P04AtanDown = N3.frac (23906061387) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (23906061387 : Int) * (23906061387 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (571499771039012363769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G020082P04AtanDown * q11EdgeS000G020082P04AtanDown) = N3.frac (571499771039012363769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G020082P04AtanDown ^ 2) = (q11EdgeS000G020082P04AtanDown * q11EdgeS000G020082P04AtanDown) := pow_two q11EdgeS000G020082P04AtanDown
  have hBridge8 : (q11EdgeS000G020082P04AtanDown ^ 2) = N3.frac (571499771039012363769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G020082P04AtanDown ^ 2)) = N3.frac (-571499771039012363769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (571499771039012363769) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G020082P04AtanH1 = N3.frac (822121834690276222740554931065510167320623038010071201356138445899606076597518784353882892810178761) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_bc99cc0650763262
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G020082P04AtanH2 = N3.frac (136001302240382866050321489169839623513181521812867791791349228748926435557) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_ca633c8cb73f24ac
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-571499771039012363769 : Int) * (136001302240382866050321489169839623513181521812867791791349228748926435557 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-77724713091386327176141936589132267139401032413371691157524370649505942675942468319170220134333 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G020082P04AtanDown ^ 2)) * q11EdgeS000G020082P04AtanH2) = N3.frac (-77724713091386327176141936589132267139401032413371691157524370649505942675942468319170220134333) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-77724713091386327176141936589132267139401032413371691157524370649505942675942468319170220134333 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (822121834690276222740554931065510167320623038010071201356138445899606076597518784353882892810178761 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G020082P04AtanDown ^ 2)) * q11EdgeS000G020082P04AtanH2)) = N3.frac (822121834690276222740554931065510167320623038010071201356138445899606076597518784353882892810178761) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (822121834690276222740554931065510167320623038010071201356138445899606076597518784353882892810178761 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (822121834690276222740554931065510167320623038010071201356138445899606076597518784353882892810178761 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G020082P04AtanDown ^ 2)) * q11EdgeS000G020082P04AtanH2)) = q11EdgeS000G020082P04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G020082P04AtanDown ^ 2) 1 4 q11EdgeS000G020082P04AtanH2 q11EdgeS000G020082P04AtanH1 q11EdgeS000G020082P04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_0b66c14e8be1eafa : q11EdgeS000G020082P04AtanH0 = N3.frac (994009588916695918473095432262837736401702876188845332376709419327193062049504442531366638433913112085015221056344435046357) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G020082P04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G020082P04AtanH0_exact : hsum (-q11EdgeS000G020082P04AtanDown ^ 2) 0 6 = q11EdgeS000G020082P04AtanH0 := by
  have hBridge1 : q11EdgeS000G020082P04AtanDown = N3.frac (23906061387) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (23906061387 : Int) * (23906061387 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (571499771039012363769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G020082P04AtanDown * q11EdgeS000G020082P04AtanDown) = N3.frac (571499771039012363769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G020082P04AtanDown ^ 2) = (q11EdgeS000G020082P04AtanDown * q11EdgeS000G020082P04AtanDown) := pow_two q11EdgeS000G020082P04AtanDown
  have hBridge8 : (q11EdgeS000G020082P04AtanDown ^ 2) = N3.frac (571499771039012363769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G020082P04AtanDown ^ 2)) = N3.frac (-571499771039012363769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (571499771039012363769) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G020082P04AtanH0 = N3.frac (994009588916695918473095432262837736401702876188845332376709419327193062049504442531366638433913112085015221056344435046357) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_0b66c14e8be1eafa
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G020082P04AtanH1 = N3.frac (822121834690276222740554931065510167320623038010071201356138445899606076597518784353882892810178761) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_bc99cc0650763262
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-571499771039012363769 : Int) * (822121834690276222740554931065510167320623038010071201356138445899606076597518784353882892810178761 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-156614146763888544433448958321835215233854050405720063094432940956272426979417401046822578939953017807500153163349903403 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G020082P04AtanDown ^ 2)) * q11EdgeS000G020082P04AtanH1) = N3.frac (-156614146763888544433448958321835215233854050405720063094432940956272426979417401046822578939953017807500153163349903403) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-156614146763888544433448958321835215233854050405720063094432940956272426979417401046822578939953017807500153163349903403 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (994009588916695918473095432262837736401702876188845332376709419327193062049504442531366638433913112085015221056344435046357 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G020082P04AtanDown ^ 2)) * q11EdgeS000G020082P04AtanH1)) = N3.frac (994009588916695918473095432262837736401702876188845332376709419327193062049504442531366638433913112085015221056344435046357) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (994009588916695918473095432262837736401702876188845332376709419327193062049504442531366638433913112085015221056344435046357 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (994009588916695918473095432262837736401702876188845332376709419327193062049504442531366638433913112085015221056344435046357 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G020082P04AtanDown ^ 2)) * q11EdgeS000G020082P04AtanH1)) = q11EdgeS000G020082P04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G020082P04AtanDown ^ 2) 0 5 q11EdgeS000G020082P04AtanH1 q11EdgeS000G020082P04AtanH0 q11EdgeS000G020082P04AtanH1_exact hBridge33
theorem q11EdgeS000G020082P04AtanP0_exact : (q11EdgeS000G020082P04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G020082P04AtanP0 := by
  have hBridge1 : q11EdgeS000G020082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G020082P04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_58ee804bd1e73213 : q11EdgeS000G020082P04AtanP1 = N3.frac (571499771039012363769) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G020082P04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G020082P04AtanP1_exact : (q11EdgeS000G020082P04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G020082P04AtanP1 := by
  have hBridge1 : q11EdgeS000G020082P04AtanP1 = N3.frac (571499771039012363769) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_58ee804bd1e73213
  have hBridge2 : q11EdgeS000G020082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G020082P04AtanDown = N3.frac (23906061387) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (23906061387 : Int) * (23906061387 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (571499771039012363769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G020082P04AtanDown * q11EdgeS000G020082P04AtanDown) = N3.frac (571499771039012363769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G020082P04AtanDown ^ 2) = (q11EdgeS000G020082P04AtanDown * q11EdgeS000G020082P04AtanDown) := pow_two q11EdgeS000G020082P04AtanDown
  have hBridge10 : (q11EdgeS000G020082P04AtanDown ^ 2) = N3.frac (571499771039012363769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (571499771039012363769 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (571499771039012363769 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G020082P04AtanP0 * (q11EdgeS000G020082P04AtanDown ^ 2)) = N3.frac (571499771039012363769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (571499771039012363769 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (571499771039012363769 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G020082P04AtanP0 * (q11EdgeS000G020082P04AtanDown ^ 2)) = q11EdgeS000G020082P04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G020082P04AtanDown ^ 2) 0 q11EdgeS000G020082P04AtanP0 q11EdgeS000G020082P04AtanP1 q11EdgeS000G020082P04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_4b417088ef31f003 : q11EdgeS000G020082P04AtanP2 = N3.frac (326611988297643554921826358324844783885361) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G020082P04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G020082P04AtanP2_exact : (q11EdgeS000G020082P04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G020082P04AtanP2 := by
  have hBridge1 : q11EdgeS000G020082P04AtanP2 = N3.frac (326611988297643554921826358324844783885361) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_4b417088ef31f003
  have hBridge2 : q11EdgeS000G020082P04AtanP1 = N3.frac (571499771039012363769) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_58ee804bd1e73213
  have hBridge3 : q11EdgeS000G020082P04AtanDown = N3.frac (23906061387) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (23906061387 : Int) * (23906061387 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (571499771039012363769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G020082P04AtanDown * q11EdgeS000G020082P04AtanDown) = N3.frac (571499771039012363769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G020082P04AtanDown ^ 2) = (q11EdgeS000G020082P04AtanDown * q11EdgeS000G020082P04AtanDown) := pow_two q11EdgeS000G020082P04AtanDown
  have hBridge10 : (q11EdgeS000G020082P04AtanDown ^ 2) = N3.frac (571499771039012363769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (571499771039012363769 : Int) * (571499771039012363769 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (326611988297643554921826358324844783885361 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G020082P04AtanP1 * (q11EdgeS000G020082P04AtanDown ^ 2)) = N3.frac (326611988297643554921826358324844783885361) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (326611988297643554921826358324844783885361 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (326611988297643554921826358324844783885361 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G020082P04AtanP1 * (q11EdgeS000G020082P04AtanDown ^ 2)) = q11EdgeS000G020082P04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G020082P04AtanDown ^ 2) 1 q11EdgeS000G020082P04AtanP1 q11EdgeS000G020082P04AtanP2 q11EdgeS000G020082P04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_b81861003551d9c1 : q11EdgeS000G020082P04AtanP3 = N3.frac (186658676530699877176233728094521357849849687931728892525885609) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G020082P04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G020082P04AtanP3_exact : (q11EdgeS000G020082P04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G020082P04AtanP3 := by
  have hBridge1 : q11EdgeS000G020082P04AtanP3 = N3.frac (186658676530699877176233728094521357849849687931728892525885609) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_b81861003551d9c1
  have hBridge2 : q11EdgeS000G020082P04AtanP2 = N3.frac (326611988297643554921826358324844783885361) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_4b417088ef31f003
  have hBridge3 : q11EdgeS000G020082P04AtanDown = N3.frac (23906061387) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (23906061387 : Int) * (23906061387 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (571499771039012363769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G020082P04AtanDown * q11EdgeS000G020082P04AtanDown) = N3.frac (571499771039012363769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G020082P04AtanDown ^ 2) = (q11EdgeS000G020082P04AtanDown * q11EdgeS000G020082P04AtanDown) := pow_two q11EdgeS000G020082P04AtanDown
  have hBridge10 : (q11EdgeS000G020082P04AtanDown ^ 2) = N3.frac (571499771039012363769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (326611988297643554921826358324844783885361 : Int) * (571499771039012363769 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (186658676530699877176233728094521357849849687931728892525885609 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G020082P04AtanP2 * (q11EdgeS000G020082P04AtanDown ^ 2)) = N3.frac (186658676530699877176233728094521357849849687931728892525885609) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (186658676530699877176233728094521357849849687931728892525885609 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (186658676530699877176233728094521357849849687931728892525885609 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G020082P04AtanP2 * (q11EdgeS000G020082P04AtanDown ^ 2)) = q11EdgeS000G020082P04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G020082P04AtanDown ^ 2) 2 q11EdgeS000G020082P04AtanP2 q11EdgeS000G020082P04AtanP3 q11EdgeS000G020082P04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_2da52b7783b42753 : q11EdgeS000G020082P04AtanP4 = N3.frac (106675390899740050465401468753058073087588651465782685420190973908002893627190100321) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G020082P04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G020082P04AtanP4_exact : (q11EdgeS000G020082P04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G020082P04AtanP4 := by
  have hBridge1 : q11EdgeS000G020082P04AtanP4 = N3.frac (106675390899740050465401468753058073087588651465782685420190973908002893627190100321) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_2da52b7783b42753
  have hBridge2 : q11EdgeS000G020082P04AtanP3 = N3.frac (186658676530699877176233728094521357849849687931728892525885609) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_b81861003551d9c1
  have hBridge3 : q11EdgeS000G020082P04AtanDown = N3.frac (23906061387) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (23906061387 : Int) * (23906061387 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (571499771039012363769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G020082P04AtanDown * q11EdgeS000G020082P04AtanDown) = N3.frac (571499771039012363769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G020082P04AtanDown ^ 2) = (q11EdgeS000G020082P04AtanDown * q11EdgeS000G020082P04AtanDown) := pow_two q11EdgeS000G020082P04AtanDown
  have hBridge10 : (q11EdgeS000G020082P04AtanDown ^ 2) = N3.frac (571499771039012363769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (186658676530699877176233728094521357849849687931728892525885609 : Int) * (571499771039012363769 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (106675390899740050465401468753058073087588651465782685420190973908002893627190100321 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G020082P04AtanP3 * (q11EdgeS000G020082P04AtanDown ^ 2)) = N3.frac (106675390899740050465401468753058073087588651465782685420190973908002893627190100321) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (106675390899740050465401468753058073087588651465782685420190973908002893627190100321 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (106675390899740050465401468753058073087588651465782685420190973908002893627190100321 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G020082P04AtanP3 * (q11EdgeS000G020082P04AtanDown ^ 2)) = q11EdgeS000G020082P04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G020082P04AtanDown ^ 2) 3 q11EdgeS000G020082P04AtanP3 q11EdgeS000G020082P04AtanP4 q11EdgeS000G020082P04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_e4c81b68e969fced : q11EdgeS000G020082P04AtanP5 = N3.frac (60964961474698581955486313871731004166879365633368816523423449544604811666825898133407078554038455669849) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G020082P04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G020082P04AtanP5_exact : (q11EdgeS000G020082P04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G020082P04AtanP5 := by
  have hBridge1 : q11EdgeS000G020082P04AtanP5 = N3.frac (60964961474698581955486313871731004166879365633368816523423449544604811666825898133407078554038455669849) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_e4c81b68e969fced
  have hBridge2 : q11EdgeS000G020082P04AtanP4 = N3.frac (106675390899740050465401468753058073087588651465782685420190973908002893627190100321) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_2da52b7783b42753
  have hBridge3 : q11EdgeS000G020082P04AtanDown = N3.frac (23906061387) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (23906061387 : Int) * (23906061387 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (571499771039012363769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G020082P04AtanDown * q11EdgeS000G020082P04AtanDown) = N3.frac (571499771039012363769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G020082P04AtanDown ^ 2) = (q11EdgeS000G020082P04AtanDown * q11EdgeS000G020082P04AtanDown) := pow_two q11EdgeS000G020082P04AtanDown
  have hBridge10 : (q11EdgeS000G020082P04AtanDown ^ 2) = N3.frac (571499771039012363769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (106675390899740050465401468753058073087588651465782685420190973908002893627190100321 : Int) * (571499771039012363769 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (60964961474698581955486313871731004166879365633368816523423449544604811666825898133407078554038455669849 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G020082P04AtanP4 * (q11EdgeS000G020082P04AtanDown ^ 2)) = N3.frac (60964961474698581955486313871731004166879365633368816523423449544604811666825898133407078554038455669849) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (60964961474698581955486313871731004166879365633368816523423449544604811666825898133407078554038455669849 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (60964961474698581955486313871731004166879365633368816523423449544604811666825898133407078554038455669849 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G020082P04AtanP4 * (q11EdgeS000G020082P04AtanDown ^ 2)) = q11EdgeS000G020082P04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G020082P04AtanDown ^ 2) 4 q11EdgeS000G020082P04AtanP4 q11EdgeS000G020082P04AtanP5 q11EdgeS000G020082P04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_7d0f0d4b25cf4f3a : q11EdgeS000G020082P04AtanP6 = N3.frac (34841461524192449135799172340204283697036483984369501195306458905924517675948069384205420010982603580422061861186129753300881) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS000G020082P04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G020082P04AtanP6_exact : (q11EdgeS000G020082P04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G020082P04AtanP6 := by
  have hBridge1 : q11EdgeS000G020082P04AtanP6 = N3.frac (34841461524192449135799172340204283697036483984369501195306458905924517675948069384205420010982603580422061861186129753300881) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_7d0f0d4b25cf4f3a
  have hBridge2 : q11EdgeS000G020082P04AtanP5 = N3.frac (60964961474698581955486313871731004166879365633368816523423449544604811666825898133407078554038455669849) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_e4c81b68e969fced
  have hBridge3 : q11EdgeS000G020082P04AtanDown = N3.frac (23906061387) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (23906061387 : Int) * (23906061387 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (571499771039012363769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G020082P04AtanDown * q11EdgeS000G020082P04AtanDown) = N3.frac (571499771039012363769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G020082P04AtanDown ^ 2) = (q11EdgeS000G020082P04AtanDown * q11EdgeS000G020082P04AtanDown) := pow_two q11EdgeS000G020082P04AtanDown
  have hBridge10 : (q11EdgeS000G020082P04AtanDown ^ 2) = N3.frac (571499771039012363769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (60964961474698581955486313871731004166879365633368816523423449544604811666825898133407078554038455669849 : Int) * (571499771039012363769 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (34841461524192449135799172340204283697036483984369501195306458905924517675948069384205420010982603580422061861186129753300881 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G020082P04AtanP5 * (q11EdgeS000G020082P04AtanDown ^ 2)) = N3.frac (34841461524192449135799172340204283697036483984369501195306458905924517675948069384205420010982603580422061861186129753300881) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (34841461524192449135799172340204283697036483984369501195306458905924517675948069384205420010982603580422061861186129753300881 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (34841461524192449135799172340204283697036483984369501195306458905924517675948069384205420010982603580422061861186129753300881 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G020082P04AtanP5 * (q11EdgeS000G020082P04AtanDown ^ 2)) = q11EdgeS000G020082P04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G020082P04AtanDown ^ 2) 5 q11EdgeS000G020082P04AtanP5 q11EdgeS000G020082P04AtanP6 q11EdgeS000G020082P04AtanP5_exact hBridge19
def q11EdgeS000G020082P04AtanSeries : QI := ⟨((28727528052872266078120610516276174914103356154457300336184046582624724610154278573046960360420570987621712559008177782746906880340465933517265403548733470169 : Rat) / (385 * 2 ^ 520)), ((28727528054074139270041602143117152179994845442725657648934669896628878064681622529709464029606364026723824009860904583401313427671476701053547214994865195559 : Rat) / (385 * 2 ^ 520))⟩
def q11EdgeS000G020082P04AtanShifted : QI := ⟨((28727528052872266078120610516276174914103356154457300336184046582624724610154278573046960360420570987621712559008177782746906880340465933517265403548733470169 : Rat) / (385 * 2 ^ 520)), ((28727528054074139270041602143117152179994845442725657648934669896628878064681622529709464029606364026723824009860904583401313427671476701053547214994865195559 : Rat) / (385 * 2 ^ 520))⟩
def q11EdgeS000G020082P04AtanPositive : QI := ⟨((39044156447890724441958449937311999609315166718933877582829147083221351316581795743776176095732603513864085040267149155280129755013861638698859487665303908261940692336016821 : Rat) / (7343292236328125 * 2 ^ 520)), ((39044156447913648353978720463715745052975169786091321550350289180511239410741294245289248853133231355608890855105355957835596487936326221016154785762835398493637822581801547 : Rat) / (7343292236328125 * 2 ^ 520))⟩
def q11EdgeS000G020082P04AtanValue : QI := ⟨((425801632697 : Rat) / 274877906944), ((851603265395 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_92902d6b40a53208 : q11EdgeS000G020082P04AtanSeries.lo = N3.frac (28727528052872266078120610516276174914103356154457300336184046582624724610154278573046960360420570987621712559008177782746906880340465933517265403548733470169) (((385 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G020082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1e5f8f042c10b0ef : q11EdgeS000G020082P04AtanSeries.hi = N3.frac (28727528054074139270041602143117152179994845442725657648934669896628878064681622529709464029606364026723824009860904583401313427671476701053547214994865195559) (((385 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G020082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G020082P04AtanSeries_exact : atser q11EdgeS000G020082P04AtanRatio = q11EdgeS000G020082P04AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G020082P04AtanRatio q11EdgeS000G020082P04AtanDown q11EdgeS000G020082P04AtanUp q11EdgeS000G020082P04AtanH0 q11EdgeS000G020082P04AtanP6 q11EdgeS000G020082P04AtanSeries
    q11EdgeS000G020082P04AtanDown_exact q11EdgeS000G020082P04AtanUp_exact q11EdgeS000G020082P04AtanH0_exact q11EdgeS000G020082P04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G020082P04AtanDown = N3.frac (23906061387) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G020082P04AtanUp = N3.frac (5976515347) (274877906944) := rfl
  have hBridge6 : q11EdgeS000G020082P04AtanH0 = N3.frac (994009588916695918473095432262837736401702876188845332376709419327193062049504442531366638433913112085015221056344435046357) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_0b66c14e8be1eafa
  have hBridge7 : q11EdgeS000G020082P04AtanP6 = N3.frac (34841461524192449135799172340204283697036483984369501195306458905924517675948069384205420010982603580422061861186129753300881) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_7d0f0d4b25cf4f3a
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (23906061387 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 23906061387 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G020082P04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (23906061387 : Int) * (994009588916695918473095432262837736401702876188845332376709419327193062049504442531366638433913112085015221056344435046357 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (23762854251909167456230166711584699245239233449504997120446033987497001579755953236084064531404960400128585437402345050034044632717159 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G020082P04AtanDown * q11EdgeS000G020082P04AtanH0) = N3.frac (23762854251909167456230166711584699245239233449504997120446033987497001579755953236084064531404960400128585437402345050034044632717159) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (23906061387 : Int) * (34841461524192449135799172340204283697036483984369501195306458905924517675948069384205420010982603580422061861186129753300881 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (832922118010143274642290113268716054181717496108979644065566082882624377549581120122950059000668335382655802222627090515358027067181947 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G020082P04AtanDown * q11EdgeS000G020082P04AtanP6) = N3.frac (832922118010143274642290113268716054181717496108979644065566082882624377549581120122950059000668335382655802222627090515358027067181947) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (832922118010143274642290113268716054181717496108979644065566082882624377549581120122950059000668335382655802222627090515358027067181947 : Int) * 1 * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (64070932154626405741714624097593542629362884316075357235812775606355721349967778470996158384666795029435061709432853116566002082090919 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G020082P04AtanDown * q11EdgeS000G020082P04AtanP6) / (13 : Rat)) = N3.frac (64070932154626405741714624097593542629362884316075357235812775606355721349967778470996158384666795029435061709432853116566002082090919) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt31 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : ((23762854251909167456230166711584699245239233449504997120446033987497001579755953236084064531404960400128585437402345050034044632717159 : Int) * ((1 * 2 ^ 520 : Nat) : Int) - (64070932154626405741714624097593542629362884316075357235812775606355721349967778470996158384666795029435061709432853116566002082090919 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((385 * 2 ^ 520 : Nat) : Int) : Int) = (28727528052872266078120610516276174914103356154457300336184046582624724610154278573046960360420570987621712559008177782746906880340465933517265403548733470169 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((1 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G020082P04AtanDown * q11EdgeS000G020082P04AtanH0) - ((q11EdgeS000G020082P04AtanDown * q11EdgeS000G020082P04AtanP6) / (13 : Rat))) = N3.frac (28727528052872266078120610516276174914103356154457300336184046582624724610154278573046960360420570987621712559008177782746906880340465933517265403548733470169) (((385 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt36 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt37 : ((23762854251909167456230166711584699245239233449504997120446033987497001579755953236084064531404960400128585437402345050034044632717159 : Int) * ((1 * 2 ^ 520 : Nat) : Int) + (64070932154626405741714624097593542629362884316075357235812775606355721349967778470996158384666795029435061709432853116566002082090919 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((385 * 2 ^ 520 : Nat) : Int) : Int) = (28727528052872266078169945134035237246524476415012447364008656003548102635225854410263854265860046177044379600964371214919571877856729230417021225151943477799 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((1 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G020082P04AtanDown * q11EdgeS000G020082P04AtanH0) + ((q11EdgeS000G020082P04AtanDown * q11EdgeS000G020082P04AtanP6) / (13 : Rat))) = N3.frac (28727528052872266078169945134035237246524476415012447364008656003548102635225854410263854265860046177044379600964371214919571877856729230417021225151943477799) (((385 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((5976515347 : Int) * 1099511627776 - (23906061387 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS000G020082P04AtanUp - q11EdgeS000G020082P04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt47 : ((28727528052872266078169945134035237246524476415012447364008656003548102635225854410263854265860046177044379600964371214919571877856729230417021225151943477799 : Int) * 1099511627776 + (1 : Int) * ((385 * 2 ^ 520 : Nat) : Int)) * (((385 * 2 ^ 520 : Nat) : Int) : Int) = (28727528054074139270041602143117152179994845442725657648934669896628878064681622529709464029606364026723824009860904583401313427671476701053547214994865195559 : Int) * ((385 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G020082P04AtanDown * q11EdgeS000G020082P04AtanH0) + ((q11EdgeS000G020082P04AtanDown * q11EdgeS000G020082P04AtanP6) / (13 : Rat))) + (q11EdgeS000G020082P04AtanUp - q11EdgeS000G020082P04AtanDown)) = N3.frac (28727528054074139270041602143117152179994845442725657648934669896628878064681622529709464029606364026723824009860904583401313427671476701053547214994865195559) (((385 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G020082P04AtanSeries.lo = N3.frac (28727528052872266078120610516276174914103356154457300336184046582624724610154278573046960360420570987621712559008177782746906880340465933517265403548733470169) (((385 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_92902d6b40a53208
  have hBridge52 : q11EdgeS000G020082P04AtanSeries.hi = N3.frac (28727528054074139270041602143117152179994845442725657648934669896628878064681622529709464029606364026723824009860904583401313427671476701053547214994865195559) (((385 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1e5f8f042c10b0ef
  have hInt53 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt54 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt55 : (28727528052872266078120610516276174914103356154457300336184046582624724610154278573046960360420570987621712559008177782746906880340465933517265403548733470169 : Int) * ((385 * 2 ^ 520 : Nat) : Int) = (28727528052872266078120610516276174914103356154457300336184046582624724610154278573046960360420570987621712559008177782746906880340465933517265403548733470169 : Int) * ((385 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G020082P04AtanDown * q11EdgeS000G020082P04AtanH0) - ((q11EdgeS000G020082P04AtanDown * q11EdgeS000G020082P04AtanP6) / (13 : Rat))) = q11EdgeS000G020082P04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt58 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt59 : (28727528054074139270041602143117152179994845442725657648934669896628878064681622529709464029606364026723824009860904583401313427671476701053547214994865195559 : Int) * ((385 * 2 ^ 520 : Nat) : Int) = (28727528054074139270041602143117152179994845442725657648934669896628878064681622529709464029606364026723824009860904583401313427671476701053547214994865195559 : Int) * ((385 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G020082P04AtanDown * q11EdgeS000G020082P04AtanH0) + ((q11EdgeS000G020082P04AtanDown * q11EdgeS000G020082P04AtanP6) / (13 : Rat))) + (q11EdgeS000G020082P04AtanUp - q11EdgeS000G020082P04AtanDown)) = q11EdgeS000G020082P04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_545f4892275e1517 : q11EdgeS000G020082P04AtanShifted.lo = N3.frac (28727528052872266078120610516276174914103356154457300336184046582624724610154278573046960360420570987621712559008177782746906880340465933517265403548733470169) (((385 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G020082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_758511a0c07c5365 : q11EdgeS000G020082P04AtanShifted.hi = N3.frac (28727528054074139270041602143117152179994845442725657648934669896628878064681622529709464029606364026723824009860904583401313427671476701053547214994865195559) (((385 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G020082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G020082P04AtanShifted_exact : atanS q11EdgeS000G020082P04AtanReduced = q11EdgeS000G020082P04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G020082P04AtanReduced q11EdgeS000G020082P04AtanRatio q11EdgeS000G020082P04AtanIndex q11EdgeS000G020082P04AtanSeries q11EdgeS000G020082P04AtanShifted
    q11EdgeS000G020082P04AtanIndex_exact q11EdgeS000G020082P04AtanRatio_exact q11EdgeS000G020082P04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G020082P04AtanSeries.lo = N3.frac (28727528052872266078120610516276174914103356154457300336184046582624724610154278573046960360420570987621712559008177782746906880340465933517265403548733470169) (((385 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_92902d6b40a53208
  have hBridge5 : q11EdgeS000G020082P04AtanSeries.hi = N3.frac (28727528054074139270041602143117152179994845442725657648934669896628878064681622529709464029606364026723824009860904583401313427671476701053547214994865195559) (((385 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1e5f8f042c10b0ef
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt8 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt9 : ((0 : Int) * ((385 * 2 ^ 520 : Nat) : Int) + (28727528052872266078120610516276174914103356154457300336184046582624724610154278573046960360420570987621712559008177782746906880340465933517265403548733470169 : Int) * 1) * (((385 * 2 ^ 520 : Nat) : Int) : Int) = (28727528052872266078120610516276174914103356154457300336184046582624724610154278573046960360420570987621712559008177782746906880340465933517265403548733470169 : Int) * 1 * ((385 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G020082P04AtanSeries.lo) = N3.frac (28727528052872266078120610516276174914103356154457300336184046582624724610154278573046960360420570987621712559008177782746906880340465933517265403548733470169) (((385 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt13 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : ((0 : Int) * ((385 * 2 ^ 520 : Nat) : Int) + (28727528054074139270041602143117152179994845442725657648934669896628878064681622529709464029606364026723824009860904583401313427671476701053547214994865195559 : Int) * 1) * (((385 * 2 ^ 520 : Nat) : Int) : Int) = (28727528054074139270041602143117152179994845442725657648934669896628878064681622529709464029606364026723824009860904583401313427671476701053547214994865195559 : Int) * 1 * ((385 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G020082P04AtanSeries.hi) = N3.frac (28727528054074139270041602143117152179994845442725657648934669896628878064681622529709464029606364026723824009860904583401313427671476701053547214994865195559) (((385 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G020082P04AtanShifted.lo = N3.frac (28727528052872266078120610516276174914103356154457300336184046582624724610154278573046960360420570987621712559008177782746906880340465933517265403548733470169) (((385 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_545f4892275e1517
  have hBridge17 : q11EdgeS000G020082P04AtanShifted.hi = N3.frac (28727528054074139270041602143117152179994845442725657648934669896628878064681622529709464029606364026723824009860904583401313427671476701053547214994865195559) (((385 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_758511a0c07c5365
  have hInt18 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt19 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt20 : (28727528052872266078120610516276174914103356154457300336184046582624724610154278573046960360420570987621712559008177782746906880340465933517265403548733470169 : Int) * ((385 * 2 ^ 520 : Nat) : Int) = (28727528052872266078120610516276174914103356154457300336184046582624724610154278573046960360420570987621712559008177782746906880340465933517265403548733470169 : Int) * ((385 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G020082P04AtanSeries.lo) = q11EdgeS000G020082P04AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt24 : (28727528054074139270041602143117152179994845442725657648934669896628878064681622529709464029606364026723824009860904583401313427671476701053547214994865195559 : Int) * ((385 * 2 ^ 520 : Nat) : Int) = (28727528054074139270041602143117152179994845442725657648934669896628878064681622529709464029606364026723824009860904583401313427671476701053547214994865195559 : Int) * ((385 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G020082P04AtanSeries.hi) = q11EdgeS000G020082P04AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G020082P04AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_be37abe0a13db62b : q11EdgeS000G020082P04AtanPositive.lo = N3.frac (39044156447890724441958449937311999609315166718933877582829147083221351316581795743776176095732603513864085040267149155280129755013861638698859487665303908261940692336016821) (((7343292236328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G020082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ce93f7b6fc149f8c : q11EdgeS000G020082P04AtanPositive.hi = N3.frac (39044156447913648353978720463715745052975169786091321550350289180511239410741294245289248853133231355608890855105355957835596487936326221016154785762835398493637822581801547) (((7343292236328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G020082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G020082P04AtanPositive_exact : atanP q11EdgeS000G020082P04AtanMagnitude = q11EdgeS000G020082P04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G020082P04AtanMagnitude q11EdgeS000G020082P04AtanReduced q11EdgeS000G020082P04AtanShifted q11EdgeS000G020082P04AtanPositive
    q11EdgeS000G020082P04AtanReduced_exact q11EdgeS000G020082P04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G020082P04AtanMagnitude = N3.frac (8280887069175287684699) (180046658550000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (180046658550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 180046658549999999999 rfl
  have hInt7 : (1 : Int) * 180046658550000000000 < (8280887069175287684699 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8100840410625287684698 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G020082P04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G020082P04AtanShifted.lo = N3.frac (28727528052872266078120610516276174914103356154457300336184046582624724610154278573046960360420570987621712559008177782746906880340465933517265403548733470169) (((385 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_545f4892275e1517
  have hBridge24 : q11EdgeS000G020082P04AtanShifted.hi = N3.frac (28727528054074139270041602143117152179994845442725657648934669896628878064681622529709464029606364026723824009860904583401313427671476701053547214994865195559) (((385 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_758511a0c07c5365
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (((7343292236328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7343292236328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt33 : ((157079632679489661923 : Int) * ((385 * 2 ^ 520 : Nat) : Int) - (28727528054074139270041602143117152179994845442725657648934669896628878064681622529709464029606364026723824009860904583401313427671476701053547214994865195559 : Int) * 100000000000000000000) * (((7343292236328125 * 2 ^ 520 : Nat) : Int) : Int) = (39044156447890724441958449937311999609315166718933877582829147083221351316581795743776176095732603513864085040267149155280129755013861638698859487665303908261940692336016821 : Int) * 100000000000000000000 * ((385 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G020082P04AtanShifted.hi) = N3.frac (39044156447890724441958449937311999609315166718933877582829147083221351316581795743776176095732603513864085040267149155280129755013861638698859487665303908261940692336016821) (((7343292236328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt42 : (((7343292236328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7343292236328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt43 : ((314159265358979323847 : Int) * ((385 * 2 ^ 520 : Nat) : Int) - (28727528052872266078120610516276174914103356154457300336184046582624724610154278573046960360420570987621712559008177782746906880340465933517265403548733470169 : Int) * 200000000000000000000) * (((7343292236328125 * 2 ^ 520 : Nat) : Int) : Int) = (39044156447913648353978720463715745052975169786091321550350289180511239410741294245289248853133231355608890855105355957835596487936326221016154785762835398493637822581801547 : Int) * 200000000000000000000 * ((385 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G020082P04AtanShifted.lo) = N3.frac (39044156447913648353978720463715745052975169786091321550350289180511239410741294245289248853133231355608890855105355957835596487936326221016154785762835398493637822581801547) (((7343292236328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G020082P04AtanPositive.lo = N3.frac (39044156447890724441958449937311999609315166718933877582829147083221351316581795743776176095732603513864085040267149155280129755013861638698859487665303908261940692336016821) (((7343292236328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_be37abe0a13db62b
  have hBridge46 : q11EdgeS000G020082P04AtanPositive.hi = N3.frac (39044156447913648353978720463715745052975169786091321550350289180511239410741294245289248853133231355608890855105355957835596487936326221016154785762835398493637822581801547) (((7343292236328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ce93f7b6fc149f8c
  have hInt47 : (((7343292236328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7343292236328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt48 : (((7343292236328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7343292236328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt49 : (39044156447890724441958449937311999609315166718933877582829147083221351316581795743776176095732603513864085040267149155280129755013861638698859487665303908261940692336016821 : Int) * ((7343292236328125 * 2 ^ 520 : Nat) : Int) = (39044156447890724441958449937311999609315166718933877582829147083221351316581795743776176095732603513864085040267149155280129755013861638698859487665303908261940692336016821 : Int) * ((7343292236328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G020082P04AtanShifted.hi) = q11EdgeS000G020082P04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((7343292236328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7343292236328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt52 : (((7343292236328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7343292236328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt53 : (39044156447913648353978720463715745052975169786091321550350289180511239410741294245289248853133231355608890855105355957835596487936326221016154785762835398493637822581801547 : Int) * ((7343292236328125 * 2 ^ 520 : Nat) : Int) = (39044156447913648353978720463715745052975169786091321550350289180511239410741294245289248853133231355608890855105355957835596487936326221016154785762835398493637822581801547 : Int) * ((7343292236328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G020082P04AtanShifted.lo) = q11EdgeS000G020082P04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G020082P04AtanValue_exact : atanI q11EdgeS000G020082P04AtanArgument = q11EdgeS000G020082P04AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G020082P04AtanArgument q11EdgeS000G020082P04AtanMagnitude q11EdgeS000G020082P04AtanPositive q11EdgeS000G020082P04AtanValue
    q11EdgeS000G020082P04AtanMagnitude_exact q11EdgeS000G020082P04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G020082P04AtanArgument = N3.frac (8280887069175287684699) (180046658550000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (180046658550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 180046658549999999999 rfl
  have hInt7 : (0 : Int) * 180046658550000000000 ≤ (8280887069175287684699 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8280887069175287684699 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G020082P04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G020082P04AtanPositive.lo = N3.frac (39044156447890724441958449937311999609315166718933877582829147083221351316581795743776176095732603513864085040267149155280129755013861638698859487665303908261940692336016821) (((7343292236328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_be37abe0a13db62b
  have hBridge10 : q11EdgeS000G020082P04AtanPositive.hi = N3.frac (39044156447913648353978720463715745052975169786091321550350289180511239410741294245289248853133231355608890855105355957835596487936326221016154785762835398493637822581801547) (((7343292236328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ce93f7b6fc149f8c
  have hInt11 : 0 < ((7343292236328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 7343292236328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt12 : (1703206530788 : Int) * ((7343292236328125 * 2 ^ 520 : Nat) : Int) ≤ (39044156447890724441958449937311999609315166718933877582829147083221351316581795743776176095732603513864085040267149155280129755013861638698859487665303908261940692336016821 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 7298060419829854645440909805019348053175239747259543040052445369091387527865301493537750242231215460274601500403949508449687175259023590773733994867168019146262809826820096 rfl
  have hInt13 : (39044156447890724441958449937311999609315166718933877582829147083221351316581795743776176095732603513864085040267149155280129755013861638698859487665303908261940692336016821 : Int) * 1099511627776 < ((1703206530788 : Int)+1) * ((7343292236328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 17907047260970437753660650860553165418892904007272055838968898165248842704450692579063429468678246549787225967378263038321285700144293935736895667571027180853737190173179903 rfl
  have hBridge14 : (rdn q11EdgeS000G020082P04AtanPositive.lo) = N3.frac (1703206530788) 1099511627776 := root129_rdn_cert (1703206530788 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((7343292236328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 7343292236328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt16 : ((1703206530790 : Int)-1) * ((7343292236328125 * 2 ^ 520 : Nat) : Int) < (39044156447913648353978720463715745052975169786091321550350289180511239410741294245289248853133231355608890855105355957835596487936326221016154785762835398493637822581801547 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 7298060559431021440397889281200106056540957997410567246834518388943713266020733854021639372538918915999589587299201004674396801253005393151109164501327886716909856564969471 rfl
  have hInt17 : (39044156447913648353978720463715745052975169786091321550350289180511239410741294245289248853133231355608890855105355957835596487936326221016154785762835398493637822581801547 : Int) * 1099511627776 ≤ (1703206530790 : Int) * ((7343292236328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 17907047121369270958703671384372407415527185757121031632186825145396516966295260218579540338370543094062237880483011542096576074150312133359520497936867313283090143435030528 rfl
  have hBridge18 : (rup q11EdgeS000G020082P04AtanPositive.hi) = N3.frac (1703206530790) 1099511627776 := root129_rup_cert (1703206530790 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G020082P04AtanValue.lo = N3.frac (425801632697) (274877906944) := rfl
  have hBridge20 : q11EdgeS000G020082P04AtanValue.hi = N3.frac (851603265395) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1703206530788 : Int) * 274877906944 = (425801632697 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G020082P04AtanPositive.lo) = q11EdgeS000G020082P04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1703206530790 : Int) * 549755813888 = (851603265395 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G020082P04AtanPositive.hi) = q11EdgeS000G020082P04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G020082P04 : EV := ⟨⟨((-26273662745 : Rat) / 34359738368), ((-210189301649 : Rat) / 274877906944)⟩, ⟨((1109410008323 : Rat) / 2199023255552), ((34669062807 : Rat) / 68719476736)⟩, ⟨((425801632697 : Rat) / 274877906944), ((851603265395 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS000G020082P04AtU_exact : edge q11EdgeS000G020082P04U q11EdgeS000G020082Y = q11EdgeS000G020082P04 := by
  refine q11Edge082_exact q11EdgeS000G020082P04U q11EdgeS000G020082Y q11EdgeS000G020082P04LogArgument q11EdgeS000G020082P04AtanArgument q11EdgeS000G020082P04LogValue q11EdgeS000G020082P04AtanValue q11EdgeS000G020082P04
    q11EdgeS000G020082P04LogArgument_exact q11EdgeS000G020082P04AtanArgument_exact q11EdgeS000G020082P04LogValue_exact q11EdgeS000G020082P04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G020082P04U = N3.frac (8280887069175287684699) (5001236315068554005000) := rfl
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
  have hInt18 : (0 : Int) * 5001236315068554005000 ≤ (8280887069175287684699 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8280887069175287684699 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G020082P04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1000247263013710801 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1000247263013710800 rfl
  have hInt22 : (0 : Int) * 1000247263013710801 ≤ (36009331710000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 36009331710000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G020082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G020082P04LogValue.lo = N3.frac (1109410008323) (1099511627776) := rfl
  have hBridge25 : q11EdgeS000G020082P04LogValue.hi = N3.frac (34669062807) (34359738368) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1109410008323 : Int) * (2199023255552 : Int) = (1109410008323 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G020082P04LogValue.lo) = N3.frac (1109410008323) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (34669062807 : Int) * (68719476736 : Int) = (34669062807 : Int) * 2 * 34359738368 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G020082P04LogValue.hi) = N3.frac (34669062807) (68719476736) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G020082P04AtanValue.lo = N3.frac (425801632697) (274877906944) := rfl
  have hBridge37 : q11EdgeS000G020082P04AtanValue.hi = N3.frac (851603265395) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1109410008323 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1089613247229 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G020082P04LogValue.lo) - (1 : Rat)) = N3.frac (-1089613247229) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5001236315068554005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (10997834963346939622136228085760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (8280887069175287684699 : Int) * (-1089613247229 : Int) * (10997834963346939622136228085760000 : Int) = (-9022964249380721965125130487449071 : Int) * 5001236315068554005000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS000G020082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G020082P04LogValue.lo) - (1 : Rat))) = N3.frac (-9022964249380721965125130487449071) (10997834963346939622136228085760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1000247263013710801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2148014641278699144948482048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (36009331710000000 : Int) * (425801632697 : Int) * (2148014641278699144948482048 : Int) = (119787751831608241577109375 : Int) * 1000247263013710801 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS000G020082Y * q11EdgeS000G020082P04AtanValue.lo) = N3.frac (119787751831608241577109375) (2148014641278699144948482048) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (10997834963346939622136228085760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2148014641278699144948482048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (379235688391273780073663037440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-9022964249380721965125130487449071 : Int) * 2148014641278699144948482048 + (119787751831608241577109375 : Int) * 10997834963346939622136228085760000) * (379235688391273780073663037440000 : Int) = (-289987964138030612698287258187899 : Int) * 10997834963346939622136228085760000 * 2148014641278699144948482048 := rfl
  have hBridge57 : ((q11EdgeS000G020082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G020082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS000G020082Y * q11EdgeS000G020082P04AtanValue.lo)) = N3.frac (-289987964138030612698287258187899) (379235688391273780073663037440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((34669062807 : Int) * 1 - (1 : Int) * 68719476736) * (68719476736 : Int) = (-34050413929 : Int) * 68719476736 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G020082P04LogValue.hi) - (1 : Rat)) = N3.frac (-34050413929) (68719476736) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5001236315068554005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (343682342604591863191757127680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (8280887069175287684699 : Int) * (-34050413929 : Int) * (343682342604591863191757127680000 : Int) = (-281967632404722202321656989772371 : Int) * 5001236315068554005000 * 68719476736 := rfl
  have hBridge67 : (q11EdgeS000G020082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G020082P04LogValue.hi) - (1 : Rat))) = N3.frac (-281967632404722202321656989772371) (343682342604591863191757127680000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1000247263013710801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4296029282557398289896964096 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (36009331710000000 : Int) * (851603265395 : Int) * (4296029282557398289896964096 : Int) = (239575503663497806058203125 : Int) * 1000247263013710801 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS000G020082Y * q11EdgeS000G020082P04AtanValue.hi) = N3.frac (239575503663497806058203125) (4296029282557398289896964096) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (343682342604591863191757127680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4296029282557398289896964096 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (343682342604591863191757127680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-281967632404722202321656989772371 : Int) * 4296029282557398289896964096 + (239575503663497806058203125 : Int) * 343682342604591863191757127680000) * (343682342604591863191757127680000 : Int) = (-262801592111642377837000739772371 : Int) * 343682342604591863191757127680000 * 4296029282557398289896964096 := rfl
  have hBridge77 : ((q11EdgeS000G020082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G020082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS000G020082Y * q11EdgeS000G020082P04AtanValue.hi)) = N3.frac (-262801592111642377837000739772371) (343682342604591863191757127680000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (379235688391273780073663037440000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-840757207840 : Int) * 379235688391273780073663037440000 ≤ (-289987964138030612698287258187899 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 273293040922726061650967974117376 rfl
  have hInt80 : (-289987964138030612698287258187899 : Int) * 1099511627776 < ((-840757207840 : Int)+1) * 379235688391273780073663037440000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 105942647468547718422695063322623 rfl
  have hBridge81 : (rdn ((q11EdgeS000G020082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G020082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS000G020082Y * q11EdgeS000G020082P04AtanValue.lo))) = N3.frac (-840757207840) 1099511627776 := root129_rdn_cert (-840757207840 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (343682342604591863191757127680000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-840757206596 : Int)-1) * 343682342604591863191757127680000 < (-262801592111642377837000739772371 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 153464226033397835465245383983103 rfl
  have hInt84 : (-262801592111642377837000739772371 : Int) * 1099511627776 ≤ (-840757206596 : Int) * 343682342604591863191757127680000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 190218116571194027726511743696896 rfl
  have hBridge85 : (rup ((q11EdgeS000G020082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G020082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS000G020082Y * q11EdgeS000G020082P04AtanValue.hi))) = N3.frac (-840757206596) 1099511627776 := root129_rup_cert (-840757206596 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G020082P04.g.lo = N3.frac (-26273662745) (34359738368) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-840757207840 : Int) * 34359738368 = (-26273662745 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G020082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G020082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS000G020082Y * q11EdgeS000G020082P04AtanValue.lo))) = q11EdgeS000G020082P04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G020082P04.g.hi = N3.frac (-210189301649) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-840757206596 : Int) * 274877906944 = (-210189301649 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G020082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G020082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS000G020082Y * q11EdgeS000G020082P04AtanValue.hi))) = q11EdgeS000G020082P04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G020082P04.l.lo = N3.frac (1109410008323) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1109410008323 : Int) * 2199023255552 = (1109410008323 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G020082P04LogValue.lo) = q11EdgeS000G020082P04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G020082P04.l.hi = N3.frac (34669062807) (68719476736) := rfl
  have hInt102 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (34669062807 : Int) * 68719476736 = (34669062807 : Int) * 68719476736 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G020082P04LogValue.hi) = q11EdgeS000G020082P04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G020082P04.a.lo = N3.frac (425801632697) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (425801632697 : Int) * 274877906944 = (425801632697 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS000G020082P04AtanValue.lo = q11EdgeS000G020082P04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G020082P04.a.hi = N3.frac (851603265395) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (851603265395 : Int) * 549755813888 = (851603265395 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS000G020082P04AtanValue.hi = q11EdgeS000G020082P04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G020082P04_exact : edge (q11EdgeS000G020082X - pinnedEdge 4) q11EdgeS000G020082Y = q11EdgeS000G020082P04 := by
  rw [q11EdgeS000G020082P04U_exact]
  exact q11EdgeS000G020082P04AtU_exact

end Li2Lean.P0.Q11Data
end
