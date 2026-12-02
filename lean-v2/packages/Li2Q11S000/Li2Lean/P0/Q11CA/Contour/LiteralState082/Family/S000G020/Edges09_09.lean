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
def q11EdgeS000G020082F00U : Rat := ((14532432463010980190949 : Rat) / 5001236315068554005000)
def q11EdgeS000G020082F00LogArgument : Rat := ((211224010091230404423896993319367276501520601 : Rat) / 25012364679160488783694082801601540025000000)
def q11EdgeS000G020082F00AtanArgument : Rat := ((4844144154336993396983 : Rat) / 60015552850000000000)
theorem q11EdgeS000G020082F00U_exact : q11EdgeS000G020082X + frequencyEdge 0 = q11EdgeS000G020082F00U := by
  have hBridge1 : q11EdgeS000G020082X = N3.frac (12031814305476703188449) (5001236315068554005000) := rfl
  have hBridge2 : frequencyEdge 0 = N3.frac (1) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, Nat.cast_one, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5001236315068554005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5001236315068554005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12031814305476703188449 : Int) * 2 + (1 : Int) * 5001236315068554005000) * (5001236315068554005000 : Int) = (14532432463010980190949 : Int) * 5001236315068554005000 * 2 := rfl
  have hBridge7 : (q11EdgeS000G020082X + frequencyEdge 0) = N3.frac (14532432463010980190949) (5001236315068554005000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G020082F00U = N3.frac (14532432463010980190949) (5001236315068554005000) := rfl
  have hInt9 : (5001236315068554005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5001236315068554005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (14532432463010980190949 : Int) * 5001236315068554005000 = (14532432463010980190949 : Int) * 5001236315068554005000 := rfl
  have hBridge12 : (q11EdgeS000G020082X + frequencyEdge 0) = q11EdgeS000G020082F00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G020082F00LogArgument_exact : q11EdgeS000G020082F00U ^ 2 + q11EdgeS000G020082Y ^ 2 = q11EdgeS000G020082F00LogArgument := by
  have hBridge1 : q11EdgeS000G020082F00U = N3.frac (14532432463010980190949) (5001236315068554005000) := rfl
  have hInt2 : (5001236315068554005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5001236315068554005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25012364679160488783694082801601540025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (14532432463010980190949 : Int) * (14532432463010980190949 : Int) * (25012364679160488783694082801601540025000000 : Int) = (211191593291975384135794493319367276501520601 : Int) * 5001236315068554005000 * 5001236315068554005000 := rfl
  have hBridge6 : (q11EdgeS000G020082F00U * q11EdgeS000G020082F00U) = N3.frac (211191593291975384135794493319367276501520601) (25012364679160488783694082801601540025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G020082F00U ^ 2) = (q11EdgeS000G020082F00U * q11EdgeS000G020082F00U) := pow_two q11EdgeS000G020082F00U
  have hBridge8 : (q11EdgeS000G020082F00U ^ 2) = N3.frac (211191593291975384135794493319367276501520601) (25012364679160488783694082801601540025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((211191593291975384135794493319367276501520601 : Int) * 1000494587166419551347763312064061601 + (1296671970200811524100000000000000 : Int) * 25012364679160488783694082801601540025000000) * (25012364679160488783694082801601540025000000 : Int) = (211224010091230404423896993319367276501520601 : Int) * 25012364679160488783694082801601540025000000 * 1000494587166419551347763312064061601 := rfl
  have hBridge21 : ((q11EdgeS000G020082F00U ^ 2) + (q11EdgeS000G020082Y ^ 2)) = N3.frac (211224010091230404423896993319367276501520601) (25012364679160488783694082801601540025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G020082F00LogArgument = N3.frac (211224010091230404423896993319367276501520601) (25012364679160488783694082801601540025000000) := rfl
  have hInt23 : (25012364679160488783694082801601540025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25012364679160488783694082801601540025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (211224010091230404423896993319367276501520601 : Int) * 25012364679160488783694082801601540025000000 = (211224010091230404423896993319367276501520601 : Int) * 25012364679160488783694082801601540025000000 := rfl
  have hBridge26 : ((q11EdgeS000G020082F00U ^ 2) + (q11EdgeS000G020082Y ^ 2)) = q11EdgeS000G020082F00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G020082F00AtanArgument_exact : q11EdgeS000G020082F00U / q11EdgeS000G020082Y = q11EdgeS000G020082F00AtanArgument := by
  have hBridge1 : q11EdgeS000G020082F00U = N3.frac (14532432463010980190949) (5001236315068554005000) := rfl
  have hBridge2 : q11EdgeS000G020082Y = N3.frac (36009331710000000) (1000247263013710801) := rfl
  have hInt3 : (5001236315068554005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1000247263013710801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (60015552850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (36009331710000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (14532432463010980190949 : Int) * 1000247263013710801 * (60015552850000000000 : Int) = (4844144154336993396983 : Int) * 5001236315068554005000 * (36009331710000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G020082F00U / q11EdgeS000G020082Y) = N3.frac (4844144154336993396983) (60015552850000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G020082F00AtanArgument = N3.frac (4844144154336993396983) (60015552850000000000) := rfl
  have hInt10 : (60015552850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (60015552850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4844144154336993396983 : Int) * 60015552850000000000 = (4844144154336993396983 : Int) * 60015552850000000000 := rfl
  have hBridge13 : (q11EdgeS000G020082F00U / q11EdgeS000G020082Y) = q11EdgeS000G020082F00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G020082F00LogK : Int := 3
def q11EdgeS000G020082F00LogDown : Rat := ((145080279631 : Rat) / 137438953472)
def q11EdgeS000G020082F00LogUp : Rat := ((1160642237049 : Rat) / 1099511627776)
def q11EdgeS000G020082F00LogY : Rat := ((7641326159 : Rat) / 282519233103)
theorem q11EdgeS000G020082F00LogK_exact : logRed q11EdgeS000G020082F00LogArgument = q11EdgeS000G020082F00LogK := by
  have hBridge1 : q11EdgeS000G020082F00LogArgument = N3.frac (211224010091230404423896993319367276501520601) (25012364679160488783694082801601540025000000) := rfl
  have hInt2 : (25012364679160488783694082801601540025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (1479316700245768743289910125185188156839401 : Int) * 211224010091230404423896993319367276501520601 + (-12492509589913972190067384943742285616616586 : Int) * 25012364679160488783694082801601540025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G020082F00LogArgument.num = (211224010091230404423896993319367276501520601 : Int) ∧ q11EdgeS000G020082F00LogArgument.den = (25012364679160488783694082801601540025000000 : Nat) := N3.canonical hInt2 (1479316700245768743289910125185188156839401) (-12492509589913972190067384943742285616616586) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 147 ≤ 211224010091230404423896993319367276501520601 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (211224010091230404423896993319367276501520601 : Nat) < 2 ^ (147 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 211224010091230404423896993319367276501520601 = 147 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25012364679160488783694082801601540025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25012364679160488783694082801601540025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25012364679160488783694082801601540025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt12 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt13 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge14 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (3 : Int) = (8 : Rat) := hBridge14
  have hBridge16 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge15.trans hBridge11
  have hInt17 : (25012364679160488783694082801601540025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (200098917433283910269552662412812320200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (211224010091230404423896993319367276501520601 : Int) * 1 * (200098917433283910269552662412812320200000000 : Int) = (211224010091230404423896993319367276501520601 : Int) * 25012364679160488783694082801601540025000000 * (8 : Int) := rfl
  have hBridge22 : (q11EdgeS000G020082F00LogArgument / pow2z (3 : Int)) = N3.frac (211224010091230404423896993319367276501520601) (200098917433283910269552662412812320200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (200098917433283910269552662412812320200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 200098917433283910269552662412812320199999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (211224010091230404423896993319367276501520601 : Int) * 3 ≤ (4 : Int) * 200098917433283910269552662412812320200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 166723639459444427806519669693147451295438197 rfl
  have hBridge42 : (q11EdgeS000G020082F00LogArgument / pow2z (3 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (200098917433283910269552662412812320200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 200098917433283910269552662412812320199999999 rfl
  have hInt45 : (2 : Int) * 200098917433283910269552662412812320200000000 ≤ (211224010091230404423896993319367276501520601 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 233474195407123392732585655132477189104561803 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G020082F00LogArgument / pow2z (3 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (147 : Int) - 144 = 3 := rfl
  have he : (Nat.log2 q11EdgeS000G020082F00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G020082F00LogArgument.den : Int) = 3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 211224010091230404423896993319367276501520601 : Int) - (Nat.log2 25012364679160488783694082801601540025000000 : Int)) = 3
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS000G020082F00LogArgument (3) he hBridge42 hBridge46
theorem q11EdgeS000G020082F00LogDown_exact : rdn (q11EdgeS000G020082F00LogArgument / pow2z q11EdgeS000G020082F00LogK) = q11EdgeS000G020082F00LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G020082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS000G020082F00LogK]
  have hBridge8 : pow2z q11EdgeS000G020082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G020082F00LogArgument = N3.frac (211224010091230404423896993319367276501520601) (25012364679160488783694082801601540025000000) := rfl
  have hInt10 : (25012364679160488783694082801601540025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (200098917433283910269552662412812320200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (211224010091230404423896993319367276501520601 : Int) * 1 * (200098917433283910269552662412812320200000000 : Int) = (211224010091230404423896993319367276501520601 : Int) * 25012364679160488783694082801601540025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS000G020082F00LogArgument / pow2z q11EdgeS000G020082F00LogK) = N3.frac (211224010091230404423896993319367276501520601) (200098917433283910269552662412812320200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (200098917433283910269552662412812320200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1160642237048 : Int) * 200098917433283910269552662412812320200000000 ≤ (211224010091230404423896993319367276501520601 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 133308322623271852878875038671511775107813376 rfl
  have hInt18 : (211224010091230404423896993319367276501520601 : Int) * 1099511627776 < ((1160642237048 : Int)+1) * 200098917433283910269552662412812320200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 66790594810012057390677623741300545092186623 rfl
  have hBridge19 : (rdn (q11EdgeS000G020082F00LogArgument / pow2z q11EdgeS000G020082F00LogK)) = N3.frac (1160642237048) 1099511627776 := root129_rdn_cert (1160642237048 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G020082F00LogDown = N3.frac (145080279631) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1160642237048 : Int) * 137438953472 = (145080279631 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G020082F00LogArgument / pow2z q11EdgeS000G020082F00LogK)) = q11EdgeS000G020082F00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G020082F00LogUp_exact : rup (q11EdgeS000G020082F00LogArgument / pow2z q11EdgeS000G020082F00LogK) = q11EdgeS000G020082F00LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G020082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS000G020082F00LogK]
  have hBridge8 : pow2z q11EdgeS000G020082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G020082F00LogArgument = N3.frac (211224010091230404423896993319367276501520601) (25012364679160488783694082801601540025000000) := rfl
  have hInt10 : (25012364679160488783694082801601540025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (200098917433283910269552662412812320200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (211224010091230404423896993319367276501520601 : Int) * 1 * (200098917433283910269552662412812320200000000 : Int) = (211224010091230404423896993319367276501520601 : Int) * 25012364679160488783694082801601540025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS000G020082F00LogArgument / pow2z q11EdgeS000G020082F00LogK) = N3.frac (211224010091230404423896993319367276501520601) (200098917433283910269552662412812320200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (200098917433283910269552662412812320200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1160642237049 : Int)-1) * 200098917433283910269552662412812320200000000 < (211224010091230404423896993319367276501520601 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 133308322623271852878875038671511775107813375 rfl
  have hInt18 : (211224010091230404423896993319367276501520601 : Int) * 1099511627776 ≤ (1160642237049 : Int) * 200098917433283910269552662412812320200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 66790594810012057390677623741300545092186624 rfl
  have hBridge19 : (rup (q11EdgeS000G020082F00LogArgument / pow2z q11EdgeS000G020082F00LogK)) = N3.frac (1160642237049) 1099511627776 := root129_rup_cert (1160642237049 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G020082F00LogUp = N3.frac (1160642237049) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1160642237049 : Int) * 1099511627776 = (1160642237049 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G020082F00LogArgument / pow2z q11EdgeS000G020082F00LogK)) = q11EdgeS000G020082F00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G020082F00LogY_exact : logCoordinate q11EdgeS000G020082F00LogDown = q11EdgeS000G020082F00LogY := by
  have hBridge1 : q11EdgeS000G020082F00LogDown = N3.frac (145080279631) (137438953472) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((145080279631 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (7641326159 : Int) * 137438953472 * 1 := rfl
  have hBridge7 : (q11EdgeS000G020082F00LogDown - (1 : Rat)) = N3.frac (7641326159) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((145080279631 : Int) * 1 + (1 : Int) * 137438953472) * (137438953472 : Int) = (282519233103 : Int) * 137438953472 * 1 := rfl
  have hBridge13 : (q11EdgeS000G020082F00LogDown + (1 : Rat)) = N3.frac (282519233103) (137438953472) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (282519233103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (282519233103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7641326159 : Int) * 137438953472 * (282519233103 : Int) = (7641326159 : Int) * 137438953472 * (282519233103 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G020082F00LogDown - (1 : Rat)) / (q11EdgeS000G020082F00LogDown + (1 : Rat))) = N3.frac (7641326159) (282519233103) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G020082F00LogDown = ((q11EdgeS000G020082F00LogDown - (1 : Rat)) / (q11EdgeS000G020082F00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G020082F00LogDown = N3.frac (7641326159) (282519233103) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G020082F00LogY = N3.frac (7641326159) (282519233103) := rfl
  have hInt23 : (282519233103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (282519233103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7641326159 : Int) * 282519233103 = (7641326159 : Int) * 282519233103 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G020082F00LogDown = q11EdgeS000G020082F00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G020082F00LogH0 : Rat := ((415839363454793402873447445953025309724653195583570661931749045012840478599511411919867861418946748781707635682947716 : Rat) / 415737941838870221505145730265929648572970550662975355811275541494036172836645348654016912712997038197919179416362955)
def q11EdgeS000G020082F00LogH1 : Rat := ((1736972933742866300052236436854440362440300872956751204444175984713019075637814122133361909081 : Rat) / 5208631394918479687828353954586048747735293227504374764629245786748158503588422946500044333995)
def q11EdgeS000G020082F00LogH2 : Rat := ((13058238170710606852423673561315742772729372222407476708098638104162336 : Rat) / 65257072491702682133839191628196530591870528065655059652999537494684555)
def q11EdgeS000G020082F00LogH3 : Rat := ((23372797026856082330854460080872489057073660285 : Rat) / 163516485898460798178708845277238548959997615279)
def q11EdgeS000G020082F00LogH4 : Rat := ((32537548021977545197564 : Rat) / 292662762601393253698233)
def q11EdgeS000G020082F00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G020082F00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G020082F00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G020082F00LogP1 : Rat := ((58389865468217693281 : Rat) / 79817117073107251008609)
def q11EdgeS000G020082F00LogP2 : Rat := ((3409376389396561021805802431380592544961 : Rat) / 6370772177862109019949695270541761647792114881)
def q11EdgeS000G020082F00LogP3 : Rat := ((199073028707382978097465089369053717882521549857584700107041 : Rat) / 508496668766514406237707986713219718897692426485623841451944448010529)
def q11EdgeS000G020082F00LogP4 : Rat := ((11623847364574730890242094549511231902713366648506319687406951885661890806491521 : Rat) / 40586738142221919645415745100670509722612674500034089075033084052583053274714983998701644161)
def q11EdgeS000G020082F00LogP5 : Rat := ((678714883840615319184177251033685748401178459790895595283761048853733236063744806139025703305170401 : Rat) / 3239516429913274453286849846228023235633536758412794980347601622031450697428405314187144774386989908035733865582049)
def q11EdgeS000G020082F00LogP6 : Rat := ((39630070758730527311430786632015040574396790051942234263030989563693829332067315579998915452578096110701447756857775681 : Rat) / 258568862146642267679290189371267025753130560817504959093996901528062009012047524480989335241359572111792581833957586931319750186094859841)
theorem q11EdgeS000G020082F00LogH6_exact : hsum (q11EdgeS000G020082F00LogY ^ 2) 6 0 = q11EdgeS000G020082F00LogH6 := by
  have hBridge1 : q11EdgeS000G020082F00LogY = N3.frac (7641326159) (282519233103) := rfl
  have hInt2 : (282519233103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (282519233103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (79817117073107251008609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (7641326159 : Int) * (7641326159 : Int) * (79817117073107251008609 : Int) = (58389865468217693281 : Int) * 282519233103 * 282519233103 := rfl
  have hBridge6 : (q11EdgeS000G020082F00LogY * q11EdgeS000G020082F00LogY) = N3.frac (58389865468217693281) (79817117073107251008609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G020082F00LogY ^ 2) = (q11EdgeS000G020082F00LogY * q11EdgeS000G020082F00LogY) := pow_two q11EdgeS000G020082F00LogY
  have hBridge8 : (q11EdgeS000G020082F00LogY ^ 2) = N3.frac (58389865468217693281) (79817117073107251008609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G020082F00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G020082F00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G020082F00LogH5_exact : hsum (q11EdgeS000G020082F00LogY ^ 2) 5 1 = q11EdgeS000G020082F00LogH5 := by
  have hBridge1 : q11EdgeS000G020082F00LogY = N3.frac (7641326159) (282519233103) := rfl
  have hInt2 : (282519233103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (282519233103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (79817117073107251008609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (7641326159 : Int) * (7641326159 : Int) * (79817117073107251008609 : Int) = (58389865468217693281 : Int) * 282519233103 * 282519233103 := rfl
  have hBridge6 : (q11EdgeS000G020082F00LogY * q11EdgeS000G020082F00LogY) = N3.frac (58389865468217693281) (79817117073107251008609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G020082F00LogY ^ 2) = (q11EdgeS000G020082F00LogY * q11EdgeS000G020082F00LogY) := pow_two q11EdgeS000G020082F00LogY
  have hBridge8 : (q11EdgeS000G020082F00LogY ^ 2) = N3.frac (58389865468217693281) (79817117073107251008609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G020082F00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G020082F00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (79817117073107251008609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (58389865468217693281 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 79817117073107251008609 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G020082F00LogY ^ 2) * q11EdgeS000G020082F00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G020082F00LogY ^ 2) * q11EdgeS000G020082F00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G020082F00LogY ^ 2) * q11EdgeS000G020082F00LogH6)) = q11EdgeS000G020082F00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G020082F00LogY ^ 2) 5 0 q11EdgeS000G020082F00LogH6 q11EdgeS000G020082F00LogH5 q11EdgeS000G020082F00LogH6_exact hBridge32
theorem q11EdgeS000G020082F00LogH4_exact : hsum (q11EdgeS000G020082F00LogY ^ 2) 4 2 = q11EdgeS000G020082F00LogH4 := by
  have hBridge1 : q11EdgeS000G020082F00LogY = N3.frac (7641326159) (282519233103) := rfl
  have hInt2 : (282519233103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (282519233103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (79817117073107251008609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (7641326159 : Int) * (7641326159 : Int) * (79817117073107251008609 : Int) = (58389865468217693281 : Int) * 282519233103 * 282519233103 := rfl
  have hBridge6 : (q11EdgeS000G020082F00LogY * q11EdgeS000G020082F00LogY) = N3.frac (58389865468217693281) (79817117073107251008609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G020082F00LogY ^ 2) = (q11EdgeS000G020082F00LogY * q11EdgeS000G020082F00LogY) := pow_two q11EdgeS000G020082F00LogY
  have hBridge8 : (q11EdgeS000G020082F00LogY ^ 2) = N3.frac (58389865468217693281) (79817117073107251008609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G020082F00LogH4 = N3.frac (32537548021977545197564) (292662762601393253698233) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G020082F00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (79817117073107251008609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (877988287804179761094699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (58389865468217693281 : Int) * (1 : Int) * (877988287804179761094699 : Int) = (58389865468217693281 : Int) * 79817117073107251008609 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G020082F00LogY ^ 2) * q11EdgeS000G020082F00LogH5) = N3.frac (58389865468217693281) (877988287804179761094699) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (877988287804179761094699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (292662762601393253698233 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 877988287804179761094699 + (58389865468217693281 : Int) * 9) * (292662762601393253698233 : Int) = (32537548021977545197564 : Int) * 9 * 877988287804179761094699 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G020082F00LogY ^ 2) * q11EdgeS000G020082F00LogH5)) = N3.frac (32537548021977545197564) (292662762601393253698233) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (292662762601393253698233 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (292662762601393253698233 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (32537548021977545197564 : Int) * 292662762601393253698233 = (32537548021977545197564 : Int) * 292662762601393253698233 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G020082F00LogY ^ 2) * q11EdgeS000G020082F00LogH5)) = q11EdgeS000G020082F00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G020082F00LogY ^ 2) 4 1 q11EdgeS000G020082F00LogH5 q11EdgeS000G020082F00LogH4 q11EdgeS000G020082F00LogH5_exact hBridge32
theorem q11EdgeS000G020082F00LogH3_exact : hsum (q11EdgeS000G020082F00LogY ^ 2) 3 3 = q11EdgeS000G020082F00LogH3 := by
  have hBridge1 : q11EdgeS000G020082F00LogY = N3.frac (7641326159) (282519233103) := rfl
  have hInt2 : (282519233103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (282519233103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (79817117073107251008609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (7641326159 : Int) * (7641326159 : Int) * (79817117073107251008609 : Int) = (58389865468217693281 : Int) * 282519233103 * 282519233103 := rfl
  have hBridge6 : (q11EdgeS000G020082F00LogY * q11EdgeS000G020082F00LogY) = N3.frac (58389865468217693281) (79817117073107251008609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G020082F00LogY ^ 2) = (q11EdgeS000G020082F00LogY * q11EdgeS000G020082F00LogY) := pow_two q11EdgeS000G020082F00LogY
  have hBridge8 : (q11EdgeS000G020082F00LogY ^ 2) = N3.frac (58389865468217693281) (79817117073107251008609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G020082F00LogH3 = N3.frac (23372797026856082330854460080872489057073660285) (163516485898460798178708845277238548959997615279) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G020082F00LogH4 = N3.frac (32537548021977545197564) (292662762601393253698233) := rfl
  have hInt19 : (79817117073107251008609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (292662762601393253698233 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (23359497985494399739815549325319792708571087897 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (58389865468217693281 : Int) * (32537548021977545197564 : Int) * (23359497985494399739815549325319792708571087897 : Int) = (1899863051668941576987250793242335500367484 : Int) * 79817117073107251008609 * 292662762601393253698233 := rfl
  have hBridge23 : ((q11EdgeS000G020082F00LogY ^ 2) * q11EdgeS000G020082F00LogH4) = N3.frac (1899863051668941576987250793242335500367484) (23359497985494399739815549325319792708571087897) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (23359497985494399739815549325319792708571087897 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (163516485898460798178708845277238548959997615279 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 23359497985494399739815549325319792708571087897 + (1899863051668941576987250793242335500367484 : Int) * 7) * (163516485898460798178708845277238548959997615279 : Int) = (23372797026856082330854460080872489057073660285 : Int) * 7 * 23359497985494399739815549325319792708571087897 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G020082F00LogY ^ 2) * q11EdgeS000G020082F00LogH4)) = N3.frac (23372797026856082330854460080872489057073660285) (163516485898460798178708845277238548959997615279) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (163516485898460798178708845277238548959997615279 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (163516485898460798178708845277238548959997615279 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (23372797026856082330854460080872489057073660285 : Int) * 163516485898460798178708845277238548959997615279 = (23372797026856082330854460080872489057073660285 : Int) * 163516485898460798178708845277238548959997615279 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G020082F00LogY ^ 2) * q11EdgeS000G020082F00LogH4)) = q11EdgeS000G020082F00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G020082F00LogY ^ 2) 3 2 q11EdgeS000G020082F00LogH4 q11EdgeS000G020082F00LogH3 q11EdgeS000G020082F00LogH4_exact hBridge32
theorem q11EdgeS000G020082F00LogH2_exact : hsum (q11EdgeS000G020082F00LogY ^ 2) 2 4 = q11EdgeS000G020082F00LogH2 := by
  have hBridge1 : q11EdgeS000G020082F00LogY = N3.frac (7641326159) (282519233103) := rfl
  have hInt2 : (282519233103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (282519233103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (79817117073107251008609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (7641326159 : Int) * (7641326159 : Int) * (79817117073107251008609 : Int) = (58389865468217693281 : Int) * 282519233103 * 282519233103 := rfl
  have hBridge6 : (q11EdgeS000G020082F00LogY * q11EdgeS000G020082F00LogY) = N3.frac (58389865468217693281) (79817117073107251008609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G020082F00LogY ^ 2) = (q11EdgeS000G020082F00LogY * q11EdgeS000G020082F00LogY) := pow_two q11EdgeS000G020082F00LogY
  have hBridge8 : (q11EdgeS000G020082F00LogY ^ 2) = N3.frac (58389865468217693281) (79817117073107251008609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G020082F00LogH2 = N3.frac (13058238170710606852423673561315742772729372222407476708098638104162336) (65257072491702682133839191628196530591870528065655059652999537494684555) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G020082F00LogH3 = N3.frac (23372797026856082330854460080872489057073660285) (163516485898460798178708845277238548959997615279) := rfl
  have hInt19 : (79817117073107251008609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (163516485898460798178708845277238548959997615279 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (13051414498340536426767838325639306118374105613131011930599907498936911 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (58389865468217693281 : Int) * (23372797026856082330854460080872489057073660285 : Int) * (13051414498340536426767838325639306118374105613131011930599907498936911 : Int) = (1364734474014085131167047135287330871053321855292955499746121045085 : Int) * 79817117073107251008609 * 163516485898460798178708845277238548959997615279 := rfl
  have hBridge23 : ((q11EdgeS000G020082F00LogY ^ 2) * q11EdgeS000G020082F00LogH3) = N3.frac (1364734474014085131167047135287330871053321855292955499746121045085) (13051414498340536426767838325639306118374105613131011930599907498936911) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (13051414498340536426767838325639306118374105613131011930599907498936911 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (65257072491702682133839191628196530591870528065655059652999537494684555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 13051414498340536426767838325639306118374105613131011930599907498936911 + (1364734474014085131167047135287330871053321855292955499746121045085 : Int) * 5) * (65257072491702682133839191628196530591870528065655059652999537494684555 : Int) = (13058238170710606852423673561315742772729372222407476708098638104162336 : Int) * 5 * 13051414498340536426767838325639306118374105613131011930599907498936911 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G020082F00LogY ^ 2) * q11EdgeS000G020082F00LogH3)) = N3.frac (13058238170710606852423673561315742772729372222407476708098638104162336) (65257072491702682133839191628196530591870528065655059652999537494684555) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (65257072491702682133839191628196530591870528065655059652999537494684555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (65257072491702682133839191628196530591870528065655059652999537494684555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (13058238170710606852423673561315742772729372222407476708098638104162336 : Int) * 65257072491702682133839191628196530591870528065655059652999537494684555 = (13058238170710606852423673561315742772729372222407476708098638104162336 : Int) * 65257072491702682133839191628196530591870528065655059652999537494684555 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G020082F00LogY ^ 2) * q11EdgeS000G020082F00LogH3)) = q11EdgeS000G020082F00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G020082F00LogY ^ 2) 2 3 q11EdgeS000G020082F00LogH3 q11EdgeS000G020082F00LogH2 q11EdgeS000G020082F00LogH3_exact hBridge32
theorem q11EdgeS000G020082F00LogH1_exact : hsum (q11EdgeS000G020082F00LogY ^ 2) 1 5 = q11EdgeS000G020082F00LogH1 := by
  have hBridge1 : q11EdgeS000G020082F00LogY = N3.frac (7641326159) (282519233103) := rfl
  have hInt2 : (282519233103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (282519233103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (79817117073107251008609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (7641326159 : Int) * (7641326159 : Int) * (79817117073107251008609 : Int) = (58389865468217693281 : Int) * 282519233103 * 282519233103 := rfl
  have hBridge6 : (q11EdgeS000G020082F00LogY * q11EdgeS000G020082F00LogY) = N3.frac (58389865468217693281) (79817117073107251008609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G020082F00LogY ^ 2) = (q11EdgeS000G020082F00LogY * q11EdgeS000G020082F00LogY) := pow_two q11EdgeS000G020082F00LogY
  have hBridge8 : (q11EdgeS000G020082F00LogY ^ 2) = N3.frac (58389865468217693281) (79817117073107251008609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G020082F00LogH1 = N3.frac (1736972933742866300052236436854440362440300872956751204444175984713019075637814122133361909081) (5208631394918479687828353954586048747735293227504374764629245786748158503588422946500044333995) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G020082F00LogH2 = N3.frac (13058238170710606852423673561315742772729372222407476708098638104162336) (65257072491702682133839191628196530591870528065655059652999537494684555) := rfl
  have hInt19 : (79817117073107251008609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (65257072491702682133839191628196530591870528065655059652999537494684555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5208631394918479687828353954586048747735293227504374764629245786748158503588422946500044333995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (58389865468217693281 : Int) * (13058238170710606852423673561315742772729372222407476708098638104162336 : Int) * (5208631394918479687828353954586048747735293227504374764629245786748158503588422946500044333995 : Int) = (762468770039737442785118659090779861869797121959616234427389130299574441673139966680464416 : Int) * 79817117073107251008609 * 65257072491702682133839191628196530591870528065655059652999537494684555 := rfl
  have hBridge23 : ((q11EdgeS000G020082F00LogY ^ 2) * q11EdgeS000G020082F00LogH2) = N3.frac (762468770039737442785118659090779861869797121959616234427389130299574441673139966680464416) (5208631394918479687828353954586048747735293227504374764629245786748158503588422946500044333995) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5208631394918479687828353954586048747735293227504374764629245786748158503588422946500044333995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5208631394918479687828353954586048747735293227504374764629245786748158503588422946500044333995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 5208631394918479687828353954586048747735293227504374764629245786748158503588422946500044333995 + (762468770039737442785118659090779861869797121959616234427389130299574441673139966680464416 : Int) * 3) * (5208631394918479687828353954586048747735293227504374764629245786748158503588422946500044333995 : Int) = (1736972933742866300052236436854440362440300872956751204444175984713019075637814122133361909081 : Int) * 3 * 5208631394918479687828353954586048747735293227504374764629245786748158503588422946500044333995 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G020082F00LogY ^ 2) * q11EdgeS000G020082F00LogH2)) = N3.frac (1736972933742866300052236436854440362440300872956751204444175984713019075637814122133361909081) (5208631394918479687828353954586048747735293227504374764629245786748158503588422946500044333995) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5208631394918479687828353954586048747735293227504374764629245786748158503588422946500044333995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5208631394918479687828353954586048747735293227504374764629245786748158503588422946500044333995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1736972933742866300052236436854440362440300872956751204444175984713019075637814122133361909081 : Int) * 5208631394918479687828353954586048747735293227504374764629245786748158503588422946500044333995 = (1736972933742866300052236436854440362440300872956751204444175984713019075637814122133361909081 : Int) * 5208631394918479687828353954586048747735293227504374764629245786748158503588422946500044333995 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G020082F00LogY ^ 2) * q11EdgeS000G020082F00LogH2)) = q11EdgeS000G020082F00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G020082F00LogY ^ 2) 1 4 q11EdgeS000G020082F00LogH2 q11EdgeS000G020082F00LogH1 q11EdgeS000G020082F00LogH2_exact hBridge32
theorem q11EdgeS000G020082F00LogH0_exact : hsum (q11EdgeS000G020082F00LogY ^ 2) 0 6 = q11EdgeS000G020082F00LogH0 := by
  have hBridge1 : q11EdgeS000G020082F00LogY = N3.frac (7641326159) (282519233103) := rfl
  have hInt2 : (282519233103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (282519233103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (79817117073107251008609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (7641326159 : Int) * (7641326159 : Int) * (79817117073107251008609 : Int) = (58389865468217693281 : Int) * 282519233103 * 282519233103 := rfl
  have hBridge6 : (q11EdgeS000G020082F00LogY * q11EdgeS000G020082F00LogY) = N3.frac (58389865468217693281) (79817117073107251008609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G020082F00LogY ^ 2) = (q11EdgeS000G020082F00LogY * q11EdgeS000G020082F00LogY) := pow_two q11EdgeS000G020082F00LogY
  have hBridge8 : (q11EdgeS000G020082F00LogY ^ 2) = N3.frac (58389865468217693281) (79817117073107251008609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G020082F00LogH0 = N3.frac (415839363454793402873447445953025309724653195583570661931749045012840478599511411919867861418946748781707635682947716) (415737941838870221505145730265929648572970550662975355811275541494036172836645348654016912712997038197919179416362955) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G020082F00LogH1 = N3.frac (1736972933742866300052236436854440362440300872956751204444175984713019075637814122133361909081) (5208631394918479687828353954586048747735293227504374764629245786748158503588422946500044333995) := rfl
  have hInt19 : (79817117073107251008609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5208631394918479687828353954586048747735293227504374764629245786748158503588422946500044333995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (415737941838870221505145730265929648572970550662975355811275541494036172836645348654016912712997038197919179416362955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (58389865468217693281 : Int) * (1736972933742866300052236436854440362440300872956751204444175984713019075637814122133361909081 : Int) * (415737941838870221505145730265929648572970550662975355811275541494036172836645348654016912712997038197919179416362955 : Int) = (101421615923181368301715687095661151682644920595306120473503518804305762866063265850948705949710583788456266584761 : Int) * 79817117073107251008609 * 5208631394918479687828353954586048747735293227504374764629245786748158503588422946500044333995 := rfl
  have hBridge23 : ((q11EdgeS000G020082F00LogY ^ 2) * q11EdgeS000G020082F00LogH1) = N3.frac (101421615923181368301715687095661151682644920595306120473503518804305762866063265850948705949710583788456266584761) (415737941838870221505145730265929648572970550662975355811275541494036172836645348654016912712997038197919179416362955) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (415737941838870221505145730265929648572970550662975355811275541494036172836645348654016912712997038197919179416362955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (415737941838870221505145730265929648572970550662975355811275541494036172836645348654016912712997038197919179416362955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 415737941838870221505145730265929648572970550662975355811275541494036172836645348654016912712997038197919179416362955 + (101421615923181368301715687095661151682644920595306120473503518804305762866063265850948705949710583788456266584761 : Int) * 1) * (415737941838870221505145730265929648572970550662975355811275541494036172836645348654016912712997038197919179416362955 : Int) = (415839363454793402873447445953025309724653195583570661931749045012840478599511411919867861418946748781707635682947716 : Int) * 1 * 415737941838870221505145730265929648572970550662975355811275541494036172836645348654016912712997038197919179416362955 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G020082F00LogY ^ 2) * q11EdgeS000G020082F00LogH1)) = N3.frac (415839363454793402873447445953025309724653195583570661931749045012840478599511411919867861418946748781707635682947716) (415737941838870221505145730265929648572970550662975355811275541494036172836645348654016912712997038197919179416362955) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (415737941838870221505145730265929648572970550662975355811275541494036172836645348654016912712997038197919179416362955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (415737941838870221505145730265929648572970550662975355811275541494036172836645348654016912712997038197919179416362955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (415839363454793402873447445953025309724653195583570661931749045012840478599511411919867861418946748781707635682947716 : Int) * 415737941838870221505145730265929648572970550662975355811275541494036172836645348654016912712997038197919179416362955 = (415839363454793402873447445953025309724653195583570661931749045012840478599511411919867861418946748781707635682947716 : Int) * 415737941838870221505145730265929648572970550662975355811275541494036172836645348654016912712997038197919179416362955 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G020082F00LogY ^ 2) * q11EdgeS000G020082F00LogH1)) = q11EdgeS000G020082F00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G020082F00LogY ^ 2) 0 5 q11EdgeS000G020082F00LogH1 q11EdgeS000G020082F00LogH0 q11EdgeS000G020082F00LogH1_exact hBridge32
theorem q11EdgeS000G020082F00LogP0_exact : (q11EdgeS000G020082F00LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G020082F00LogP0 := by
  have hBridge1 : q11EdgeS000G020082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G020082F00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G020082F00LogP1_exact : (q11EdgeS000G020082F00LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G020082F00LogP1 := by
  have hBridge1 : q11EdgeS000G020082F00LogP1 = N3.frac (58389865468217693281) (79817117073107251008609) := rfl
  have hBridge2 : q11EdgeS000G020082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G020082F00LogY = N3.frac (7641326159) (282519233103) := rfl
  have hInt4 : (282519233103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (282519233103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (79817117073107251008609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (7641326159 : Int) * (7641326159 : Int) * (79817117073107251008609 : Int) = (58389865468217693281 : Int) * 282519233103 * 282519233103 := rfl
  have hBridge8 : (q11EdgeS000G020082F00LogY * q11EdgeS000G020082F00LogY) = N3.frac (58389865468217693281) (79817117073107251008609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G020082F00LogY ^ 2) = (q11EdgeS000G020082F00LogY * q11EdgeS000G020082F00LogY) := pow_two q11EdgeS000G020082F00LogY
  have hBridge10 : (q11EdgeS000G020082F00LogY ^ 2) = N3.frac (58389865468217693281) (79817117073107251008609) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (79817117073107251008609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (79817117073107251008609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (58389865468217693281 : Int) * (79817117073107251008609 : Int) = (58389865468217693281 : Int) * 1 * 79817117073107251008609 := rfl
  have hBridge15 : (q11EdgeS000G020082F00LogP0 * (q11EdgeS000G020082F00LogY ^ 2)) = N3.frac (58389865468217693281) (79817117073107251008609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (79817117073107251008609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (79817117073107251008609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (58389865468217693281 : Int) * 79817117073107251008609 = (58389865468217693281 : Int) * 79817117073107251008609 := rfl
  have hBridge19 : (q11EdgeS000G020082F00LogP0 * (q11EdgeS000G020082F00LogY ^ 2)) = q11EdgeS000G020082F00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G020082F00LogY ^ 2) 0 q11EdgeS000G020082F00LogP0 q11EdgeS000G020082F00LogP1 q11EdgeS000G020082F00LogP0_exact hBridge19
theorem q11EdgeS000G020082F00LogP2_exact : (q11EdgeS000G020082F00LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G020082F00LogP2 := by
  have hBridge1 : q11EdgeS000G020082F00LogP2 = N3.frac (3409376389396561021805802431380592544961) (6370772177862109019949695270541761647792114881) := rfl
  have hBridge2 : q11EdgeS000G020082F00LogP1 = N3.frac (58389865468217693281) (79817117073107251008609) := rfl
  have hBridge3 : q11EdgeS000G020082F00LogY = N3.frac (7641326159) (282519233103) := rfl
  have hInt4 : (282519233103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (282519233103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (79817117073107251008609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (7641326159 : Int) * (7641326159 : Int) * (79817117073107251008609 : Int) = (58389865468217693281 : Int) * 282519233103 * 282519233103 := rfl
  have hBridge8 : (q11EdgeS000G020082F00LogY * q11EdgeS000G020082F00LogY) = N3.frac (58389865468217693281) (79817117073107251008609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G020082F00LogY ^ 2) = (q11EdgeS000G020082F00LogY * q11EdgeS000G020082F00LogY) := pow_two q11EdgeS000G020082F00LogY
  have hBridge10 : (q11EdgeS000G020082F00LogY ^ 2) = N3.frac (58389865468217693281) (79817117073107251008609) := hBridge9.trans hBridge8
  have hInt11 : (79817117073107251008609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (79817117073107251008609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6370772177862109019949695270541761647792114881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (58389865468217693281 : Int) * (58389865468217693281 : Int) * (6370772177862109019949695270541761647792114881 : Int) = (3409376389396561021805802431380592544961 : Int) * 79817117073107251008609 * 79817117073107251008609 := rfl
  have hBridge15 : (q11EdgeS000G020082F00LogP1 * (q11EdgeS000G020082F00LogY ^ 2)) = N3.frac (3409376389396561021805802431380592544961) (6370772177862109019949695270541761647792114881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6370772177862109019949695270541761647792114881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (6370772177862109019949695270541761647792114881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3409376389396561021805802431380592544961 : Int) * 6370772177862109019949695270541761647792114881 = (3409376389396561021805802431380592544961 : Int) * 6370772177862109019949695270541761647792114881 := rfl
  have hBridge19 : (q11EdgeS000G020082F00LogP1 * (q11EdgeS000G020082F00LogY ^ 2)) = q11EdgeS000G020082F00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G020082F00LogY ^ 2) 1 q11EdgeS000G020082F00LogP1 q11EdgeS000G020082F00LogP2 q11EdgeS000G020082F00LogP1_exact hBridge19
theorem q11EdgeS000G020082F00LogP3_exact : (q11EdgeS000G020082F00LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G020082F00LogP3 := by
  have hBridge1 : q11EdgeS000G020082F00LogP3 = N3.frac (199073028707382978097465089369053717882521549857584700107041) (508496668766514406237707986713219718897692426485623841451944448010529) := rfl
  have hBridge2 : q11EdgeS000G020082F00LogP2 = N3.frac (3409376389396561021805802431380592544961) (6370772177862109019949695270541761647792114881) := rfl
  have hBridge3 : q11EdgeS000G020082F00LogY = N3.frac (7641326159) (282519233103) := rfl
  have hInt4 : (282519233103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (282519233103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (79817117073107251008609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (7641326159 : Int) * (7641326159 : Int) * (79817117073107251008609 : Int) = (58389865468217693281 : Int) * 282519233103 * 282519233103 := rfl
  have hBridge8 : (q11EdgeS000G020082F00LogY * q11EdgeS000G020082F00LogY) = N3.frac (58389865468217693281) (79817117073107251008609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G020082F00LogY ^ 2) = (q11EdgeS000G020082F00LogY * q11EdgeS000G020082F00LogY) := pow_two q11EdgeS000G020082F00LogY
  have hBridge10 : (q11EdgeS000G020082F00LogY ^ 2) = N3.frac (58389865468217693281) (79817117073107251008609) := hBridge9.trans hBridge8
  have hInt11 : (6370772177862109019949695270541761647792114881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (79817117073107251008609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (508496668766514406237707986713219718897692426485623841451944448010529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3409376389396561021805802431380592544961 : Int) * (58389865468217693281 : Int) * (508496668766514406237707986713219718897692426485623841451944448010529 : Int) = (199073028707382978097465089369053717882521549857584700107041 : Int) * 6370772177862109019949695270541761647792114881 * 79817117073107251008609 := rfl
  have hBridge15 : (q11EdgeS000G020082F00LogP2 * (q11EdgeS000G020082F00LogY ^ 2)) = N3.frac (199073028707382978097465089369053717882521549857584700107041) (508496668766514406237707986713219718897692426485623841451944448010529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (508496668766514406237707986713219718897692426485623841451944448010529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (508496668766514406237707986713219718897692426485623841451944448010529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (199073028707382978097465089369053717882521549857584700107041 : Int) * 508496668766514406237707986713219718897692426485623841451944448010529 = (199073028707382978097465089369053717882521549857584700107041 : Int) * 508496668766514406237707986713219718897692426485623841451944448010529 := rfl
  have hBridge19 : (q11EdgeS000G020082F00LogP2 * (q11EdgeS000G020082F00LogY ^ 2)) = q11EdgeS000G020082F00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G020082F00LogY ^ 2) 2 q11EdgeS000G020082F00LogP2 q11EdgeS000G020082F00LogP3 q11EdgeS000G020082F00LogP2_exact hBridge19
theorem q11EdgeS000G020082F00LogP4_exact : (q11EdgeS000G020082F00LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G020082F00LogP4 := by
  have hBridge1 : q11EdgeS000G020082F00LogP4 = N3.frac (11623847364574730890242094549511231902713366648506319687406951885661890806491521) (40586738142221919645415745100670509722612674500034089075033084052583053274714983998701644161) := rfl
  have hBridge2 : q11EdgeS000G020082F00LogP3 = N3.frac (199073028707382978097465089369053717882521549857584700107041) (508496668766514406237707986713219718897692426485623841451944448010529) := rfl
  have hBridge3 : q11EdgeS000G020082F00LogY = N3.frac (7641326159) (282519233103) := rfl
  have hInt4 : (282519233103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (282519233103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (79817117073107251008609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (7641326159 : Int) * (7641326159 : Int) * (79817117073107251008609 : Int) = (58389865468217693281 : Int) * 282519233103 * 282519233103 := rfl
  have hBridge8 : (q11EdgeS000G020082F00LogY * q11EdgeS000G020082F00LogY) = N3.frac (58389865468217693281) (79817117073107251008609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G020082F00LogY ^ 2) = (q11EdgeS000G020082F00LogY * q11EdgeS000G020082F00LogY) := pow_two q11EdgeS000G020082F00LogY
  have hBridge10 : (q11EdgeS000G020082F00LogY ^ 2) = N3.frac (58389865468217693281) (79817117073107251008609) := hBridge9.trans hBridge8
  have hInt11 : (508496668766514406237707986713219718897692426485623841451944448010529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (79817117073107251008609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (40586738142221919645415745100670509722612674500034089075033084052583053274714983998701644161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (199073028707382978097465089369053717882521549857584700107041 : Int) * (58389865468217693281 : Int) * (40586738142221919645415745100670509722612674500034089075033084052583053274714983998701644161 : Int) = (11623847364574730890242094549511231902713366648506319687406951885661890806491521 : Int) * 508496668766514406237707986713219718897692426485623841451944448010529 * 79817117073107251008609 := rfl
  have hBridge15 : (q11EdgeS000G020082F00LogP3 * (q11EdgeS000G020082F00LogY ^ 2)) = N3.frac (11623847364574730890242094549511231902713366648506319687406951885661890806491521) (40586738142221919645415745100670509722612674500034089075033084052583053274714983998701644161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (40586738142221919645415745100670509722612674500034089075033084052583053274714983998701644161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (40586738142221919645415745100670509722612674500034089075033084052583053274714983998701644161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (11623847364574730890242094549511231902713366648506319687406951885661890806491521 : Int) * 40586738142221919645415745100670509722612674500034089075033084052583053274714983998701644161 = (11623847364574730890242094549511231902713366648506319687406951885661890806491521 : Int) * 40586738142221919645415745100670509722612674500034089075033084052583053274714983998701644161 := rfl
  have hBridge19 : (q11EdgeS000G020082F00LogP3 * (q11EdgeS000G020082F00LogY ^ 2)) = q11EdgeS000G020082F00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G020082F00LogY ^ 2) 3 q11EdgeS000G020082F00LogP3 q11EdgeS000G020082F00LogP4 q11EdgeS000G020082F00LogP3_exact hBridge19
theorem q11EdgeS000G020082F00LogP5_exact : (q11EdgeS000G020082F00LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G020082F00LogP5 := by
  have hBridge1 : q11EdgeS000G020082F00LogP5 = N3.frac (678714883840615319184177251033685748401178459790895595283761048853733236063744806139025703305170401) (3239516429913274453286849846228023235633536758412794980347601622031450697428405314187144774386989908035733865582049) := rfl
  have hBridge2 : q11EdgeS000G020082F00LogP4 = N3.frac (11623847364574730890242094549511231902713366648506319687406951885661890806491521) (40586738142221919645415745100670509722612674500034089075033084052583053274714983998701644161) := rfl
  have hBridge3 : q11EdgeS000G020082F00LogY = N3.frac (7641326159) (282519233103) := rfl
  have hInt4 : (282519233103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (282519233103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (79817117073107251008609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (7641326159 : Int) * (7641326159 : Int) * (79817117073107251008609 : Int) = (58389865468217693281 : Int) * 282519233103 * 282519233103 := rfl
  have hBridge8 : (q11EdgeS000G020082F00LogY * q11EdgeS000G020082F00LogY) = N3.frac (58389865468217693281) (79817117073107251008609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G020082F00LogY ^ 2) = (q11EdgeS000G020082F00LogY * q11EdgeS000G020082F00LogY) := pow_two q11EdgeS000G020082F00LogY
  have hBridge10 : (q11EdgeS000G020082F00LogY ^ 2) = N3.frac (58389865468217693281) (79817117073107251008609) := hBridge9.trans hBridge8
  have hInt11 : (40586738142221919645415745100670509722612674500034089075033084052583053274714983998701644161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (79817117073107251008609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3239516429913274453286849846228023235633536758412794980347601622031450697428405314187144774386989908035733865582049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11623847364574730890242094549511231902713366648506319687406951885661890806491521 : Int) * (58389865468217693281 : Int) * (3239516429913274453286849846228023235633536758412794980347601622031450697428405314187144774386989908035733865582049 : Int) = (678714883840615319184177251033685748401178459790895595283761048853733236063744806139025703305170401 : Int) * 40586738142221919645415745100670509722612674500034089075033084052583053274714983998701644161 * 79817117073107251008609 := rfl
  have hBridge15 : (q11EdgeS000G020082F00LogP4 * (q11EdgeS000G020082F00LogY ^ 2)) = N3.frac (678714883840615319184177251033685748401178459790895595283761048853733236063744806139025703305170401) (3239516429913274453286849846228023235633536758412794980347601622031450697428405314187144774386989908035733865582049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3239516429913274453286849846228023235633536758412794980347601622031450697428405314187144774386989908035733865582049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3239516429913274453286849846228023235633536758412794980347601622031450697428405314187144774386989908035733865582049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (678714883840615319184177251033685748401178459790895595283761048853733236063744806139025703305170401 : Int) * 3239516429913274453286849846228023235633536758412794980347601622031450697428405314187144774386989908035733865582049 = (678714883840615319184177251033685748401178459790895595283761048853733236063744806139025703305170401 : Int) * 3239516429913274453286849846228023235633536758412794980347601622031450697428405314187144774386989908035733865582049 := rfl
  have hBridge19 : (q11EdgeS000G020082F00LogP4 * (q11EdgeS000G020082F00LogY ^ 2)) = q11EdgeS000G020082F00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G020082F00LogY ^ 2) 4 q11EdgeS000G020082F00LogP4 q11EdgeS000G020082F00LogP5 q11EdgeS000G020082F00LogP4_exact hBridge19
theorem q11EdgeS000G020082F00LogP6_exact : (q11EdgeS000G020082F00LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G020082F00LogP6 := by
  have hBridge1 : q11EdgeS000G020082F00LogP6 = N3.frac (39630070758730527311430786632015040574396790051942234263030989563693829332067315579998915452578096110701447756857775681) (258568862146642267679290189371267025753130560817504959093996901528062009012047524480989335241359572111792581833957586931319750186094859841) := rfl
  have hBridge2 : q11EdgeS000G020082F00LogP5 = N3.frac (678714883840615319184177251033685748401178459790895595283761048853733236063744806139025703305170401) (3239516429913274453286849846228023235633536758412794980347601622031450697428405314187144774386989908035733865582049) := rfl
  have hBridge3 : q11EdgeS000G020082F00LogY = N3.frac (7641326159) (282519233103) := rfl
  have hInt4 : (282519233103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (282519233103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (79817117073107251008609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (7641326159 : Int) * (7641326159 : Int) * (79817117073107251008609 : Int) = (58389865468217693281 : Int) * 282519233103 * 282519233103 := rfl
  have hBridge8 : (q11EdgeS000G020082F00LogY * q11EdgeS000G020082F00LogY) = N3.frac (58389865468217693281) (79817117073107251008609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G020082F00LogY ^ 2) = (q11EdgeS000G020082F00LogY * q11EdgeS000G020082F00LogY) := pow_two q11EdgeS000G020082F00LogY
  have hBridge10 : (q11EdgeS000G020082F00LogY ^ 2) = N3.frac (58389865468217693281) (79817117073107251008609) := hBridge9.trans hBridge8
  have hInt11 : (3239516429913274453286849846228023235633536758412794980347601622031450697428405314187144774386989908035733865582049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (79817117073107251008609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (258568862146642267679290189371267025753130560817504959093996901528062009012047524480989335241359572111792581833957586931319750186094859841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (678714883840615319184177251033685748401178459790895595283761048853733236063744806139025703305170401 : Int) * (58389865468217693281 : Int) * (258568862146642267679290189371267025753130560817504959093996901528062009012047524480989335241359572111792581833957586931319750186094859841 : Int) = (39630070758730527311430786632015040574396790051942234263030989563693829332067315579998915452578096110701447756857775681 : Int) * 3239516429913274453286849846228023235633536758412794980347601622031450697428405314187144774386989908035733865582049 * 79817117073107251008609 := rfl
  have hBridge15 : (q11EdgeS000G020082F00LogP5 * (q11EdgeS000G020082F00LogY ^ 2)) = N3.frac (39630070758730527311430786632015040574396790051942234263030989563693829332067315579998915452578096110701447756857775681) (258568862146642267679290189371267025753130560817504959093996901528062009012047524480989335241359572111792581833957586931319750186094859841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (258568862146642267679290189371267025753130560817504959093996901528062009012047524480989335241359572111792581833957586931319750186094859841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (258568862146642267679290189371267025753130560817504959093996901528062009012047524480989335241359572111792581833957586931319750186094859841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (39630070758730527311430786632015040574396790051942234263030989563693829332067315579998915452578096110701447756857775681 : Int) * 258568862146642267679290189371267025753130560817504959093996901528062009012047524480989335241359572111792581833957586931319750186094859841 = (39630070758730527311430786632015040574396790051942234263030989563693829332067315579998915452578096110701447756857775681 : Int) * 258568862146642267679290189371267025753130560817504959093996901528062009012047524480989335241359572111792581833957586931319750186094859841 := rfl
  have hBridge19 : (q11EdgeS000G020082F00LogP5 * (q11EdgeS000G020082F00LogY ^ 2)) = q11EdgeS000G020082F00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G020082F00LogY ^ 2) 5 q11EdgeS000G020082F00LogP5 q11EdgeS000G020082F00LogP6 q11EdgeS000G020082F00LogP5_exact hBridge19
def q11EdgeS000G020082F00LogPositive : QI := ⟨((2345861867681 : Rat) / 1099511627776), ((2345861867683 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G020082F00LogPositive_exact : logPos q11EdgeS000G020082F00LogArgument q11EdgeS000G020082F00LogK = q11EdgeS000G020082F00LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G020082F00LogArgument q11EdgeS000G020082F00LogK q11EdgeS000G020082F00LogDown q11EdgeS000G020082F00LogUp q11EdgeS000G020082F00LogY q11EdgeS000G020082F00LogH0 q11EdgeS000G020082F00LogP6 q11EdgeS000G020082F00LogPositive
    q11EdgeS000G020082F00LogDown_exact q11EdgeS000G020082F00LogUp_exact q11EdgeS000G020082F00LogY_exact q11EdgeS000G020082F00LogH0_exact q11EdgeS000G020082F00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G020082F00LogDown = N3.frac (145080279631) (137438953472) := rfl
  have hBridge5 : q11EdgeS000G020082F00LogUp = N3.frac (1160642237049) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G020082F00LogY = N3.frac (7641326159) (282519233103) := rfl
  have hBridge7 : q11EdgeS000G020082F00LogH0 = N3.frac (415839363454793402873447445953025309724653195583570661931749045012840478599511411919867861418946748781707635682947716) (415737941838870221505145730265929648572970550662975355811275541494036172836645348654016912712997038197919179416362955) := rfl
  have hBridge8 : q11EdgeS000G020082F00LogP6 = N3.frac (39630070758730527311430786632015040574396790051942234263030989563693829332067315579998915452578096110701447756857775681) (258568862146642267679290189371267025753130560817504959093996901528062009012047524480989335241359572111792581833957586931319750186094859841) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt11 : (0 : Int) * 137438953472 < (145080279631 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 145080279630 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G020082F00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (282519233103 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 282519233102 rfl
  have hInt15 : (0 : Int) * 282519233103 ≤ (7641326159 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7641326159 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS000G020082F00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (282519233103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (415737941838870221505145730265929648572970550662975355811275541494036172836645348654016912712997038197919179416362955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (117453964500137232575577510082985340564185938307907405739990120383116154397950203996924911460067614372386523699085925176098899365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (7641326159 : Int) * (415839363454793402873447445953025309724653195583570661931749045012840478599511411919867861418946748781707635682947716 : Int) * (117453964500137232575577510082985340564185938307907405739990120383116154397950203996924911460067614372386523699085925176098899365 : Int) = (3177564205909021443317499735272590984388069550615681769644019450279886440016526236522310701283984649693663937234150212500102844 : Int) * 282519233103 * 415737941838870221505145730265929648572970550662975355811275541494036172836645348654016912712997038197919179416362955 := rfl
  have hBridge21 : (q11EdgeS000G020082F00LogY * q11EdgeS000G020082F00LogH0) = N3.frac (3177564205909021443317499735272590984388069550615681769644019450279886440016526236522310701283984649693663937234150212500102844) (117453964500137232575577510082985340564185938307907405739990120383116154397950203996924911460067614372386523699085925176098899365) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (117453964500137232575577510082985340564185938307907405739990120383116154397950203996924911460067614372386523699085925176098899365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (117453964500137232575577510082985340564185938307907405739990120383116154397950203996924911460067614372386523699085925176098899365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (3177564205909021443317499735272590984388069550615681769644019450279886440016526236522310701283984649693663937234150212500102844 : Int) * (117453964500137232575577510082985340564185938307907405739990120383116154397950203996924911460067614372386523699085925176098899365 : Int) = (6355128411818042886634999470545181968776139101231363539288038900559772880033052473044621402567969299387327874468300425000205688 : Int) * 1 * 117453964500137232575577510082985340564185938307907405739990120383116154397950203996924911460067614372386523699085925176098899365 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS000G020082F00LogY * q11EdgeS000G020082F00LogH0)) = N3.frac (6355128411818042886634999470545181968776139101231363539288038900559772880033052473044621402567969299387327874468300425000205688) (117453964500137232575577510082985340564185938307907405739990120383116154397950203996924911460067614372386523699085925176098899365) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (282519233103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (258568862146642267679290189371267025753130560817504959093996901528062009012047524480989335241359572111792581833957586931319750186094859841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (73050676637984699791237907856562001859206197043593801781135390310766287619913141304158725095110677720091866402334066743264910954253061336689592516623 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7641326159 : Int) * (39630070758730527311430786632015040574396790051942234263030989563693829332067315579998915452578096110701447756857775681 : Int) * (73050676637984699791237907856562001859206197043593801781135390310766287619913141304158725095110677720091866402334066743264910954253061336689592516623 : Int) = (302826296371708555976700009609164036422584577469537163431004787180709654742007476090353969839414329801119132583649192953779339279 : Int) * 282519233103 * 258568862146642267679290189371267025753130560817504959093996901528062009012047524480989335241359572111792581833957586931319750186094859841 := rfl
  have hBridge31 : (q11EdgeS000G020082F00LogY * q11EdgeS000G020082F00LogP6) = N3.frac (302826296371708555976700009609164036422584577469537163431004787180709654742007476090353969839414329801119132583649192953779339279) (73050676637984699791237907856562001859206197043593801781135390310766287619913141304158725095110677720091866402334066743264910954253061336689592516623) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (282519233103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (282519233103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (79817117073107251008609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (7641326159 : Int) * (7641326159 : Int) * (79817117073107251008609 : Int) = (58389865468217693281 : Int) * 282519233103 * 282519233103 := rfl
  have hBridge36 : (q11EdgeS000G020082F00LogY * q11EdgeS000G020082F00LogY) = N3.frac (58389865468217693281) (79817117073107251008609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS000G020082F00LogY ^ 2) = (q11EdgeS000G020082F00LogY * q11EdgeS000G020082F00LogY) := pow_two q11EdgeS000G020082F00LogY
  have hBridge38 : (q11EdgeS000G020082F00LogY ^ 2) = N3.frac (58389865468217693281) (79817117073107251008609) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (79817117073107251008609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (79817117073107251008609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 79817117073107251008609 - (58389865468217693281 : Int) * 1) * (79817117073107251008609 : Int) = (79758727207639033315328 : Int) * 1 * 79817117073107251008609 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS000G020082F00LogY ^ 2)) = N3.frac (79758727207639033315328) (79817117073107251008609) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (73050676637984699791237907856562001859206197043593801781135390310766287619913141304158725095110677720091866402334066743264910954253061336689592516623 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (79817117073107251008609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (72997236732640243974485770529118405248037375569688879331708663873871074527267991061465229558808595621219603579017128651339594326605754380066190524416 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (79758727207639033315328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (302826296371708555976700009609164036422584577469537163431004787180709654742007476090353969839414329801119132583649192953779339279 : Int) * 79817117073107251008609 * (72997236732640243974485770529118405248037375569688879331708663873871074527267991061465229558808595621219603579017128651339594326605754380066190524416 : Int) = (302826296371708555976700009609164036422584577469537163431004787180709654742007476090353969839414329801119132583649192953779339279 : Int) * 73050676637984699791237907856562001859206197043593801781135390310766287619913141304158725095110677720091866402334066743264910954253061336689592516623 * (79758727207639033315328 : Int) := rfl
  have hBridge49 : ((q11EdgeS000G020082F00LogY * q11EdgeS000G020082F00LogP6) / ((1 : Rat) - (q11EdgeS000G020082F00LogY ^ 2))) = N3.frac (302826296371708555976700009609164036422584577469537163431004787180709654742007476090353969839414329801119132583649192953779339279) (72997236732640243974485770529118405248037375569688879331708663873871074527267991061465229558808595621219603579017128651339594326605754380066190524416) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (72997236732640243974485770529118405248037375569688879331708663873871074527267991061465229558808595621219603579017128651339594326605754380066190524416 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (36498618366320121987242885264559202624018687784844439665854331936935537263633995530732614779404297810609801789508564325669797163302877190033095262208 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (302826296371708555976700009609164036422584577469537163431004787180709654742007476090353969839414329801119132583649192953779339279 : Int) * (36498618366320121987242885264559202624018687784844439665854331936935537263633995530732614779404297810609801789508564325669797163302877190033095262208 : Int) = (302826296371708555976700009609164036422584577469537163431004787180709654742007476090353969839414329801119132583649192953779339279 : Int) * 1 * 72997236732640243974485770529118405248037375569688879331708663873871074527267991061465229558808595621219603579017128651339594326605754380066190524416 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS000G020082F00LogY * q11EdgeS000G020082F00LogP6) / ((1 : Rat) - (q11EdgeS000G020082F00LogY ^ 2)))) = N3.frac (302826296371708555976700009609164036422584577469537163431004787180709654742007476090353969839414329801119132583649192953779339279) (36498618366320121987242885264559202624018687784844439665854331936935537263633995530732614779404297810609801789508564325669797163302877190033095262208) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge60 : (q11EdgeS000G020082F00LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS000G020082F00LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS000G020082F00LogK : Rat) = N3.frac (3) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (3 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS000G020082F00LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1160642237049 : Int) * 137438953472 - (145080279631 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge70 : (q11EdgeS000G020082F00LogUp - q11EdgeS000G020082F00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1160642237048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (145080279631 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 137438953472 * (1160642237048 : Int) = (1 : Int) * 1099511627776 * (145080279631 : Int) := rfl
  have hBridge76 : ((q11EdgeS000G020082F00LogUp - q11EdgeS000G020082F00LogDown) / q11EdgeS000G020082F00LogDown) = N3.frac (1) (1160642237048) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (117453964500137232575577510082985340564185938307907405739990120383116154397950203996924911460067614372386523699085925176098899365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (36498618366320121987242885264559202624018687784844439665854331936935537263633995530732614779404297810609801789508564325669797163302877190033095262208 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (2007424010147606709298358689550756144321027828166444181621988256531454549499869754190293812867236379583539098422971037911838843981658245451820239421440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((6355128411818042886634999470545181968776139101231363539288038900559772880033052473044621402567969299387327874468300425000205688 : Int) * 36498618366320121987242885264559202624018687784844439665854331936935537263633995530732614779404297810609801789508564325669797163302877190033095262208 - (302826296371708555976700009609164036422584577469537163431004787180709654742007476090353969839414329801119132583649192953779339279 : Int) * 117453964500137232575577510082985340564185938307907405739990120383116154397950203996924911460067614372386523699085925176098899365) * (2007424010147606709298358689550756144321027828166444181621988256531454549499869754190293812867236379583539098422971037911838843981658245451820239421440 : Int) = (108616490007366766332077482312028340390415774302122237569166482692911823200393260944984019743921421613904758285967708853222589239451682874374542736583 : Int) * 117453964500137232575577510082985340564185938307907405739990120383116154397950203996924911460067614372386523699085925176098899365 * 36498618366320121987242885264559202624018687784844439665854331936935537263633995530732614779404297810609801789508564325669797163302877190033095262208 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS000G020082F00LogY * q11EdgeS000G020082F00LogH0)) - ((2 : Rat) * ((q11EdgeS000G020082F00LogY * q11EdgeS000G020082F00LogP6) / ((1 : Rat) - (q11EdgeS000G020082F00LogY ^ 2))))) = N3.frac (108616490007366766332077482312028340390415774302122237569166482692911823200393260944984019743921421613904758285967708853222589239451682874374542736583) (2007424010147606709298358689550756144321027828166444181621988256531454549499869754190293812867236379583539098422971037911838843981658245451820239421440) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS000G020082F00LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (2007424010147606709298358689550756144321027828166444181621988256531454549499869754190293812867236379583539098422971037911838843981658245451820239421440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (191442872061501189164958828883243193084814818207401674425314736989160017919527984065083867346500051458696279375359634200271496198812317414457344000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((108616490007366766332077482312028340390415774302122237569166482692911823200393260944984019743921421613904758285967708853222589239451682874374542736583 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 2007424010147606709298358689550756144321027828166444181621988256531454549499869754190293812867236379583539098422971037911838843981658245451820239421440) * (191442872061501189164958828883243193084814818207401674425314736989160017919527984065083867346500051458696279375359634200271496198812317414457344000000000000000000000 : Int) = (408452736709005800696319442293559883830456020122705822638665649974970379615320751107807233367814126811159131172522846365272363938561778424516035153300986614580509719 : Int) * 2007424010147606709298358689550756144321027828166444181621988256531454549499869754190293812867236379583539098422971037911838843981658245451820239421440 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS000G020082F00LogY * q11EdgeS000G020082F00LogH0)) - ((2 : Rat) * ((q11EdgeS000G020082F00LogY * q11EdgeS000G020082F00LogP6) / ((1 : Rat) - (q11EdgeS000G020082F00LogY ^ 2))))) + ((q11EdgeS000G020082F00LogK : Rat) * L2.lo)) = N3.frac (408452736709005800696319442293559883830456020122705822638665649974970379615320751107807233367814126811159131172522846365272363938561778424516035153300986614580509719) (191442872061501189164958828883243193084814818207401674425314736989160017919527984065083867346500051458696279375359634200271496198812317414457344000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (117453964500137232575577510082985340564185938307907405739990120383116154397950203996924911460067614372386523699085925176098899365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (36498618366320121987242885264559202624018687784844439665854331936935537263633995530732614779404297810609801789508564325669797163302877190033095262208 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2007424010147606709298358689550756144321027828166444181621988256531454549499869754190293812867236379583539098422971037911838843981658245451820239421440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((6355128411818042886634999470545181968776139101231363539288038900559772880033052473044621402567969299387327874468300425000205688 : Int) * 36498618366320121987242885264559202624018687784844439665854331936935537263633995530732614779404297810609801789508564325669797163302877190033095262208 + (302826296371708555976700009609164036422584577469537163431004787180709654742007476090353969839414329801119132583649192953779339279 : Int) * 117453964500137232575577510082985340564185938307907405739990120383116154397950203996924911460067614372386523699085925176098899365) * (2007424010147606709298358689550756144321027828166444181621988256531454549499869754190293812867236379583539098422971037911838843981658245451820239421440 : Int) = (108616490007366766365388374912916281547852775359130281575650786214560911177803787534862081765542243983843694968303285131345693823653094099290270057273 : Int) * 117453964500137232575577510082985340564185938307907405739990120383116154397950203996924911460067614372386523699085925176098899365 * 36498618366320121987242885264559202624018687784844439665854331936935537263633995530732614779404297810609801789508564325669797163302877190033095262208 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS000G020082F00LogY * q11EdgeS000G020082F00LogH0)) + ((2 : Rat) * ((q11EdgeS000G020082F00LogY * q11EdgeS000G020082F00LogP6) / ((1 : Rat) - (q11EdgeS000G020082F00LogY ^ 2))))) = N3.frac (108616490007366766365388374912916281547852775359130281575650786214560911177803787534862081765542243983843694968303285131345693823653094099290270057273) (2007424010147606709298358689550756144321027828166444181621988256531454549499869754190293812867236379583539098422971037911838843981658245451820239421440) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (2007424010147606709298358689550756144321027828166444181621988256531454549499869754190293812867236379583539098422971037911838843981658245451820239421440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1160642237048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (2007424010147606709298358689550756144321027828166444181621988256531454549499869754190293812867236379583539098422971037911838843981658245451820239421440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((108616490007366766365388374912916281547852775359130281575650786214560911177803787534862081765542243983843694968303285131345693823653094099290270057273 : Int) * 1160642237048 + (1 : Int) * 2007424010147606709298358689550756144321027828166444181621988256531454549499869754190293812867236379583539098422971037911838843981658245451820239421440) * (2007424010147606709298358689550756144321027828166444181621988256531454549499869754190293812867236379583539098422971037911838843981658245451820239421440 : Int) = (108616490009096346718463692860655885847691171760629484297578337823187632022633228244719736721896487341404904158056906907661246944996800888893482058553 : Int) * 2007424010147606709298358689550756144321027828166444181621988256531454549499869754190293812867236379583539098422971037911838843981658245451820239421440 * 1160642237048 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS000G020082F00LogY * q11EdgeS000G020082F00LogH0)) + ((2 : Rat) * ((q11EdgeS000G020082F00LogY * q11EdgeS000G020082F00LogP6) / ((1 : Rat) - (q11EdgeS000G020082F00LogY ^ 2))))) + ((q11EdgeS000G020082F00LogUp - q11EdgeS000G020082F00LogDown) / q11EdgeS000G020082F00LogDown)) = N3.frac (108616490009096346718463692860655885847691171760629484297578337823187632022633228244719736721896487341404904158056906907661246944996800888893482058553) (2007424010147606709298358689550756144321027828166444181621988256531454549499869754190293812867236379583539098422971037911838843981658245451820239421440) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS000G020082F00LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (2007424010147606709298358689550756144321027828166444181621988256531454549499869754190293812867236379583539098422971037911838843981658245451820239421440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (191442872061501189164958828883243193084814818207401674425314736989160017919527984065083867346500051458696279375359634200271496198812317414457344000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((108616490009096346718463692860655885847691171760629484297578337823187632022633228244719736721896487341404904158056906907661246944996800888893482058553 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 2007424010147606709298358689550756144321027828166444181621988256531454549499869754190293812867236379583539098422971037911838843981658245451820239421440) * (191442872061501189164958828883243193084814818207401674425314736989160017919527984065083867346500051458696279375359634200271496198812317414457344000000000000000000000 : Int) = (408452736709170746336159423618620763116761492833044368930148092698700003540253796692421994780098470052857494220188528890257608212778814779368182813929779829030913001 : Int) * 2007424010147606709298358689550756144321027828166444181621988256531454549499869754190293812867236379583539098422971037911838843981658245451820239421440 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS000G020082F00LogY * q11EdgeS000G020082F00LogH0)) + ((2 : Rat) * ((q11EdgeS000G020082F00LogY * q11EdgeS000G020082F00LogP6) / ((1 : Rat) - (q11EdgeS000G020082F00LogY ^ 2))))) + ((q11EdgeS000G020082F00LogUp - q11EdgeS000G020082F00LogDown) / q11EdgeS000G020082F00LogDown)) + ((q11EdgeS000G020082F00LogK : Rat) * L2.hi)) = N3.frac (408452736709170746336159423618620763116761492833044368930148092698700003540253796692421994780098470052857494220188528890257608212778814779368182813929779829030913001) (191442872061501189164958828883243193084814818207401674425314736989160017919527984065083867346500051458696279375359634200271496198812317414457344000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (191442872061501189164958828883243193084814818207401674425314736989160017919527984065083867346500051458696279375359634200271496198812317414457344000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (2345861867681 : Int) * 191442872061501189164958828883243193084814818207401674425314736989160017919527984065083867346500051458696279375359634200271496198812317414457344000000000000000000000 ≤ (408452736709005800696319442293559883830456020122705822638665649974970379615320751107807233367814126811159131172522846365272363938561778424516035153300986614580509719 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 73002851123625124753162297684367409455113921496899020952521460150623098033638708909352803685798112059586755523527081461388428010356609472906228264203776541478354944 rfl
  have hInt114 : (408452736709005800696319442293559883830456020122705822638665649974970379615320751107807233367814126811159131172522846365272363938561778424516035153300986614580509719 : Int) * 1099511627776 < ((2345861867681 : Int)+1) * 191442872061501189164958828883243193084814818207401674425314736989160017919527984065083867346500051458696279375359634200271496198812317414457344000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 118440020937876064411796531198875783629700896710502653472793276838536919885889275155731063660701939399109523851832552738883068188455707941551115735796223458521645055 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS000G020082F00LogY * q11EdgeS000G020082F00LogH0)) - ((2 : Rat) * ((q11EdgeS000G020082F00LogY * q11EdgeS000G020082F00LogP6) / ((1 : Rat) - (q11EdgeS000G020082F00LogY ^ 2))))) + ((q11EdgeS000G020082F00LogK : Rat) * L2.lo))) = N3.frac (2345861867681) 1099511627776 := root129_rdn_cert (2345861867681 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (191442872061501189164958828883243193084814818207401674425314736989160017919527984065083867346500051458696279375359634200271496198812317414457344000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((2345861867683 : Int)-1) * 191442872061501189164958828883243193084814818207401674425314736989160017919527984065083867346500051458696279375359634200271496198812317414457344000000000000000000000 < (408452736709170746336159423618620763116761492833044368930148092698700003540253796692421994780098470052857494220188528890257608212778814779368182813929779829030913001 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 62919628017135638471332235184695661291780680274886109819852586576910062667096587142899816578169813934393346248731169586474282245598722205923739179070134352951115775 rfl
  have hInt118 : (408452736709170746336159423618620763116761492833044368930148092698700003540253796692421994780098470052857494220188528890257608212778814779368182813929779829030913001 : Int) * 1099511627776 ≤ (2345861867683 : Int) * 191442872061501189164958828883243193084814818207401674425314736989160017919527984065083867346500051458696279375359634200271496198812317414457344000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 128523244044365550693626593698547531793034137932515564605462150412249955252431396922184050768330237524302933126628464613797213953213595208533604820929865647048884224 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS000G020082F00LogY * q11EdgeS000G020082F00LogH0)) + ((2 : Rat) * ((q11EdgeS000G020082F00LogY * q11EdgeS000G020082F00LogP6) / ((1 : Rat) - (q11EdgeS000G020082F00LogY ^ 2))))) + ((q11EdgeS000G020082F00LogUp - q11EdgeS000G020082F00LogDown) / q11EdgeS000G020082F00LogDown)) + ((q11EdgeS000G020082F00LogK : Rat) * L2.hi))) = N3.frac (2345861867683) 1099511627776 := root129_rup_cert (2345861867683 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS000G020082F00LogPositive.lo = N3.frac (2345861867681) (1099511627776) := rfl
  have hBridge121 : q11EdgeS000G020082F00LogPositive.hi = N3.frac (2345861867683) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (2345861867681 : Int) * 1099511627776 = (2345861867681 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS000G020082F00LogY * q11EdgeS000G020082F00LogH0)) - ((2 : Rat) * ((q11EdgeS000G020082F00LogY * q11EdgeS000G020082F00LogP6) / ((1 : Rat) - (q11EdgeS000G020082F00LogY ^ 2))))) + ((q11EdgeS000G020082F00LogK : Rat) * L2.lo))) = q11EdgeS000G020082F00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (2345861867683 : Int) * 1099511627776 = (2345861867683 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS000G020082F00LogY * q11EdgeS000G020082F00LogH0)) + ((2 : Rat) * ((q11EdgeS000G020082F00LogY * q11EdgeS000G020082F00LogP6) / ((1 : Rat) - (q11EdgeS000G020082F00LogY ^ 2))))) + ((q11EdgeS000G020082F00LogUp - q11EdgeS000G020082F00LogDown) / q11EdgeS000G020082F00LogDown)) + ((q11EdgeS000G020082F00LogK : Rat) * L2.hi))) = q11EdgeS000G020082F00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS000G020082F00LogValue : QI := ⟨((2345861867681 : Rat) / 1099511627776), ((2345861867683 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G020082F00LogValue_exact : logI q11EdgeS000G020082F00LogArgument = q11EdgeS000G020082F00LogValue := by
  refine q11LogI082_exact q11EdgeS000G020082F00LogArgument q11EdgeS000G020082F00LogK q11EdgeS000G020082F00LogPositive q11EdgeS000G020082F00LogValue q11EdgeS000G020082F00LogK_exact q11EdgeS000G020082F00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G020082F00LogArgument = N3.frac (211224010091230404423896993319367276501520601) (25012364679160488783694082801601540025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25012364679160488783694082801601540025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25012364679160488783694082801601540024999999 rfl
  have hInt7 : (0 : Int) * 25012364679160488783694082801601540025000000 < (211224010091230404423896993319367276501520601 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 211224010091230404423896993319367276501520600 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G020082F00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G020082F00LogPositive.lo = N3.frac (2345861867681) (1099511627776) := rfl
  have hBridge10 : q11EdgeS000G020082F00LogPositive.hi = N3.frac (2345861867683) (1099511627776) := rfl
  have hBridge11 : q11EdgeS000G020082F00LogValue.lo = N3.frac (2345861867681) (1099511627776) := rfl
  have hBridge12 : q11EdgeS000G020082F00LogValue.hi = N3.frac (2345861867683) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2345861867681 : Int) * 1099511627776 = (2345861867681 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS000G020082F00LogPositive.lo = q11EdgeS000G020082F00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2345861867683 : Int) * 1099511627776 = (2345861867683 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS000G020082F00LogPositive.hi = q11EdgeS000G020082F00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G020082F00AtanMagnitude : Rat := ((4844144154336993396983 : Rat) / 60015552850000000000)
def q11EdgeS000G020082F00AtanReduced : Rat := ((60015552850000000000 : Rat) / 4844144154336993396983)
def q11EdgeS000G020082F00AtanRatio : Rat := ((60015552850000000000 : Rat) / 4844144154336993396983)
def q11EdgeS000G020082F00AtanDown : Rat := ((13622178883 : Rat) / 1099511627776)
def q11EdgeS000G020082F00AtanUp : Rat := ((3405544721 : Rat) / 274877906944)
def q11EdgeS000G020082F00AtanIndex : Nat := 0
theorem q11EdgeS000G020082F00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G020082F00AtanArgument = q11EdgeS000G020082F00AtanMagnitude := by
  have hBridge1 : q11EdgeS000G020082F00AtanArgument = N3.frac (4844144154336993396983) (60015552850000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (60015552850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 60015552849999999999 rfl
  have hInt5 : (0 : Int) * 60015552850000000000 ≤ (4844144154336993396983 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4844144154336993396983 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G020082F00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G020082F00AtanMagnitude = N3.frac (4844144154336993396983) (60015552850000000000) := rfl
  have hInt8 : (60015552850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (60015552850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (4844144154336993396983 : Int) * 60015552850000000000 = (4844144154336993396983 : Int) * 60015552850000000000 := rfl
  have hBridge11 : q11EdgeS000G020082F00AtanArgument = q11EdgeS000G020082F00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G020082F00AtanReduced_exact : q11AtanPArg082 q11EdgeS000G020082F00AtanMagnitude = q11EdgeS000G020082F00AtanReduced := by
  have hBridge1 : q11EdgeS000G020082F00AtanMagnitude = N3.frac (4844144154336993396983) (60015552850000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (60015552850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 60015552849999999999 rfl
  have hInt5 : (1 : Int) * 60015552850000000000 < (4844144154336993396983 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4784128601486993396982 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G020082F00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (60015552850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4844144154336993396983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (4844144154336993396983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 60015552850000000000 * (4844144154336993396983 : Int) = (60015552850000000000 : Int) * 1 * (4844144154336993396983 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G020082F00AtanMagnitude) = N3.frac (60015552850000000000) (4844144154336993396983) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G020082F00AtanReduced = N3.frac (60015552850000000000) (4844144154336993396983) := rfl
  have hInt14 : (4844144154336993396983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (4844144154336993396983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (60015552850000000000 : Int) * 4844144154336993396983 = (60015552850000000000 : Int) * 4844144154336993396983 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G020082F00AtanMagnitude) = q11EdgeS000G020082F00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G020082F00AtanIndex_exact : atIdx q11EdgeS000G020082F00AtanReduced = q11EdgeS000G020082F00AtanIndex := by
  have hBridge1 : q11EdgeS000G020082F00AtanReduced = N3.frac (60015552850000000000) (4844144154336993396983) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (4844144154336993396983 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4844144154336993396982 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (60015552850000000000 : Int) * 8 < (1 : Int) * 4844144154336993396983 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4364019731536993396982 rfl
  have hBridge13 : q11EdgeS000G020082F00AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G020082F00AtanIndex]
theorem q11EdgeS000G020082F00AtanRatio_exact : (q11EdgeS000G020082F00AtanReduced - (q11EdgeS000G020082F00AtanIndex : Rat) / 4) / (1 + q11EdgeS000G020082F00AtanReduced * ((q11EdgeS000G020082F00AtanIndex : Rat) / 4)) = q11EdgeS000G020082F00AtanRatio := by
  have hBridge1 : q11EdgeS000G020082F00AtanReduced = N3.frac (60015552850000000000) (4844144154336993396983) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G020082F00AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G020082F00AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G020082F00AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G020082F00AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (4844144154336993396983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4844144154336993396983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((60015552850000000000 : Int) * 1 - (0 : Int) * 4844144154336993396983) * (4844144154336993396983 : Int) = (60015552850000000000 : Int) * 4844144154336993396983 * 1 := rfl
  have hBridge16 : (q11EdgeS000G020082F00AtanReduced - ((q11EdgeS000G020082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (60015552850000000000) (4844144154336993396983) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (4844144154336993396983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (60015552850000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4844144154336993396983 * 1 := rfl
  have hBridge22 : (q11EdgeS000G020082F00AtanReduced * ((q11EdgeS000G020082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G020082F00AtanReduced * ((q11EdgeS000G020082F00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (4844144154336993396983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4844144154336993396983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (60015552850000000000 : Int) * 1 * (4844144154336993396983 : Int) = (60015552850000000000 : Int) * 4844144154336993396983 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G020082F00AtanReduced - ((q11EdgeS000G020082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G020082F00AtanReduced * ((q11EdgeS000G020082F00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (60015552850000000000) (4844144154336993396983) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G020082F00AtanRatio = N3.frac (60015552850000000000) (4844144154336993396983) := rfl
  have hInt35 : (4844144154336993396983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (4844144154336993396983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (60015552850000000000 : Int) * 4844144154336993396983 = (60015552850000000000 : Int) * 4844144154336993396983 := rfl
  have hBridge38 : ((q11EdgeS000G020082F00AtanReduced - ((q11EdgeS000G020082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G020082F00AtanReduced * ((q11EdgeS000G020082F00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G020082F00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G020082F00AtanDown_exact : rdn q11EdgeS000G020082F00AtanRatio = q11EdgeS000G020082F00AtanDown := by
  have hBridge1 : q11EdgeS000G020082F00AtanRatio = N3.frac (60015552850000000000) (4844144154336993396983) := rfl
  have hInt2 : 0 < (4844144154336993396983 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (13622178883 : Int) * 4844144154336993396983 ≤ (60015552850000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 562771643507741490011 rfl
  have hInt4 : (60015552850000000000 : Int) * 1099511627776 < ((13622178883 : Int)+1) * 4844144154336993396983 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4281372510829251906971 rfl
  have hBridge5 : (rdn q11EdgeS000G020082F00AtanRatio) = N3.frac (13622178883) 1099511627776 := root129_rdn_cert (13622178883 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G020082F00AtanDown = N3.frac (13622178883) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (13622178883 : Int) * 1099511627776 = (13622178883 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G020082F00AtanRatio) = q11EdgeS000G020082F00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G020082F00AtanUp_exact : rup q11EdgeS000G020082F00AtanRatio = q11EdgeS000G020082F00AtanUp := by
  have hBridge1 : q11EdgeS000G020082F00AtanRatio = N3.frac (60015552850000000000) (4844144154336993396983) := rfl
  have hInt2 : 0 < (4844144154336993396983 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((13622178884 : Int)-1) * 4844144154336993396983 < (60015552850000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 562771643507741490010 rfl
  have hInt4 : (60015552850000000000 : Int) * 1099511627776 ≤ (13622178884 : Int) * 4844144154336993396983 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4281372510829251906972 rfl
  have hBridge5 : (rup q11EdgeS000G020082F00AtanRatio) = N3.frac (13622178884) 1099511627776 := root129_rup_cert (13622178884 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G020082F00AtanUp = N3.frac (3405544721) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (13622178884 : Int) * 274877906944 = (3405544721 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G020082F00AtanRatio) = q11EdgeS000G020082F00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G020082F00AtanH0 : Rat := ((8947038071871892193215756504734160651429326236848467523315495900709187554279309436823114729521133530997127635222691620318093 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS000G020082F00AtanH1 : Rat := ((2466837842489907148482956837560881413921045911588972165733560496104806958259923004503453299212516123 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS000G020082F00AtanH2 : Rat := ((1224290787057157732315594135488868551107181130372153472104964586680681362813 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS000G020082F00AtanH3 : Rat := ((144671390638136458534047400329830113053828284180719 : Rat) / (693 * 2 ^ 160))
def q11EdgeS000G020082F00AtanH4 : Rat := ((13296513941943236861618735 : Rat) / (99 * 2 ^ 80))
def q11EdgeS000G020082F00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G020082F00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G020082F00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G020082F00AtanP1 : Rat := ((185563757520451127689 : Rat) / (1 * 2 ^ 80))
def q11EdgeS000G020082F00AtanP2 : Rat := ((34433908105108782448584511458751782480721 : Rat) / (1 * 2 ^ 160))
def q11EdgeS000G020082F00AtanP3 : Rat := ((6389685374097902868898264245679110938095876429227078351783769 : Rat) / (1 * 2 ^ 240))
def q11EdgeS000G020082F00AtanP4 : Rat := ((1185694027391076300701003743415076793771267489778054823082391354100755020736679841 : Rat) / (1 * 2 ^ 320))
def q11EdgeS000G020082F00AtanP5 : Rat := ((220021838992244820281537703614445519770297719377965605304991773209349425385072884070856239774203217449 : Rat) / (1 * 2 ^ 400))
def q11EdgeS000G020082F00AtanP6 : Rat := ((40828079179960656934953342060944426433503843851212193034700471190457276047918943206718883641526675681610635145784131845361 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS000G020082F00AtanH6_exact : hsum (-q11EdgeS000G020082F00AtanDown ^ 2) 6 0 = q11EdgeS000G020082F00AtanH6 := by
  have hBridge1 : q11EdgeS000G020082F00AtanDown = N3.frac (13622178883) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (13622178883 : Int) * (13622178883 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (185563757520451127689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G020082F00AtanDown * q11EdgeS000G020082F00AtanDown) = N3.frac (185563757520451127689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G020082F00AtanDown ^ 2) = (q11EdgeS000G020082F00AtanDown * q11EdgeS000G020082F00AtanDown) := pow_two q11EdgeS000G020082F00AtanDown
  have hBridge8 : (q11EdgeS000G020082F00AtanDown ^ 2) = N3.frac (185563757520451127689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G020082F00AtanDown ^ 2)) = N3.frac (-185563757520451127689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (185563757520451127689) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G020082F00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G020082F00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G020082F00AtanH5_exact : hsum (-q11EdgeS000G020082F00AtanDown ^ 2) 5 1 = q11EdgeS000G020082F00AtanH5 := by
  have hBridge1 : q11EdgeS000G020082F00AtanDown = N3.frac (13622178883) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (13622178883 : Int) * (13622178883 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (185563757520451127689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G020082F00AtanDown * q11EdgeS000G020082F00AtanDown) = N3.frac (185563757520451127689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G020082F00AtanDown ^ 2) = (q11EdgeS000G020082F00AtanDown * q11EdgeS000G020082F00AtanDown) := pow_two q11EdgeS000G020082F00AtanDown
  have hBridge8 : (q11EdgeS000G020082F00AtanDown ^ 2) = N3.frac (185563757520451127689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G020082F00AtanDown ^ 2)) = N3.frac (-185563757520451127689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (185563757520451127689) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G020082F00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G020082F00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-185563757520451127689 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G020082F00AtanDown ^ 2)) * q11EdgeS000G020082F00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G020082F00AtanDown ^ 2)) * q11EdgeS000G020082F00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G020082F00AtanDown ^ 2)) * q11EdgeS000G020082F00AtanH6)) = q11EdgeS000G020082F00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G020082F00AtanDown ^ 2) 5 0 q11EdgeS000G020082F00AtanH6 q11EdgeS000G020082F00AtanH5 q11EdgeS000G020082F00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_1d8d55b14df2e8ea : q11EdgeS000G020082F00AtanH4 = N3.frac (13296513941943236861618735) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G020082F00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G020082F00AtanH4_exact : hsum (-q11EdgeS000G020082F00AtanDown ^ 2) 4 2 = q11EdgeS000G020082F00AtanH4 := by
  have hBridge1 : q11EdgeS000G020082F00AtanDown = N3.frac (13622178883) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (13622178883 : Int) * (13622178883 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (185563757520451127689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G020082F00AtanDown * q11EdgeS000G020082F00AtanDown) = N3.frac (185563757520451127689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G020082F00AtanDown ^ 2) = (q11EdgeS000G020082F00AtanDown * q11EdgeS000G020082F00AtanDown) := pow_two q11EdgeS000G020082F00AtanDown
  have hBridge8 : (q11EdgeS000G020082F00AtanDown ^ 2) = N3.frac (185563757520451127689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G020082F00AtanDown ^ 2)) = N3.frac (-185563757520451127689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (185563757520451127689) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G020082F00AtanH4 = N3.frac (13296513941943236861618735) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_1d8d55b14df2e8ea
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G020082F00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-185563757520451127689 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-185563757520451127689 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G020082F00AtanDown ^ 2)) * q11EdgeS000G020082F00AtanH5) = N3.frac (-185563757520451127689) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-185563757520451127689 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13296513941943236861618735 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G020082F00AtanDown ^ 2)) * q11EdgeS000G020082F00AtanH5)) = N3.frac (13296513941943236861618735) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13296513941943236861618735 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13296513941943236861618735 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G020082F00AtanDown ^ 2)) * q11EdgeS000G020082F00AtanH5)) = q11EdgeS000G020082F00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G020082F00AtanDown ^ 2) 4 1 q11EdgeS000G020082F00AtanH5 q11EdgeS000G020082F00AtanH4 q11EdgeS000G020082F00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_6080c44c56eb873e : q11EdgeS000G020082F00AtanH3 = N3.frac (144671390638136458534047400329830113053828284180719) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G020082F00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G020082F00AtanH3_exact : hsum (-q11EdgeS000G020082F00AtanDown ^ 2) 3 3 = q11EdgeS000G020082F00AtanH3 := by
  have hBridge1 : q11EdgeS000G020082F00AtanDown = N3.frac (13622178883) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (13622178883 : Int) * (13622178883 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (185563757520451127689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G020082F00AtanDown * q11EdgeS000G020082F00AtanDown) = N3.frac (185563757520451127689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G020082F00AtanDown ^ 2) = (q11EdgeS000G020082F00AtanDown * q11EdgeS000G020082F00AtanDown) := pow_two q11EdgeS000G020082F00AtanDown
  have hBridge8 : (q11EdgeS000G020082F00AtanDown ^ 2) = N3.frac (185563757520451127689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G020082F00AtanDown ^ 2)) = N3.frac (-185563757520451127689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (185563757520451127689) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G020082F00AtanH3 = N3.frac (144671390638136458534047400329830113053828284180719) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_6080c44c56eb873e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G020082F00AtanH4 = N3.frac (13296513941943236861618735) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_1d8d55b14df2e8ea
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-185563757520451127689 : Int) * (13296513941943236861618735 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-2467351088990052588199729868843698872719653415 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G020082F00AtanDown ^ 2)) * q11EdgeS000G020082F00AtanH4) = N3.frac (-2467351088990052588199729868843698872719653415) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-2467351088990052588199729868843698872719653415 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144671390638136458534047400329830113053828284180719 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G020082F00AtanDown ^ 2)) * q11EdgeS000G020082F00AtanH4)) = N3.frac (144671390638136458534047400329830113053828284180719) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144671390638136458534047400329830113053828284180719 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144671390638136458534047400329830113053828284180719 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G020082F00AtanDown ^ 2)) * q11EdgeS000G020082F00AtanH4)) = q11EdgeS000G020082F00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G020082F00AtanDown ^ 2) 3 2 q11EdgeS000G020082F00AtanH4 q11EdgeS000G020082F00AtanH3 q11EdgeS000G020082F00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_8571a599fae310f4 : q11EdgeS000G020082F00AtanH2 = N3.frac (1224290787057157732315594135488868551107181130372153472104964586680681362813) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G020082F00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G020082F00AtanH2_exact : hsum (-q11EdgeS000G020082F00AtanDown ^ 2) 2 4 = q11EdgeS000G020082F00AtanH2 := by
  have hBridge1 : q11EdgeS000G020082F00AtanDown = N3.frac (13622178883) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (13622178883 : Int) * (13622178883 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (185563757520451127689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G020082F00AtanDown * q11EdgeS000G020082F00AtanDown) = N3.frac (185563757520451127689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G020082F00AtanDown ^ 2) = (q11EdgeS000G020082F00AtanDown * q11EdgeS000G020082F00AtanDown) := pow_two q11EdgeS000G020082F00AtanDown
  have hBridge8 : (q11EdgeS000G020082F00AtanDown ^ 2) = N3.frac (185563757520451127689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G020082F00AtanDown ^ 2)) = N3.frac (-185563757520451127689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (185563757520451127689) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G020082F00AtanH2 = N3.frac (1224290787057157732315594135488868551107181130372153472104964586680681362813) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_8571a599fae310f4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G020082F00AtanH3 = N3.frac (144671390638136458534047400329830113053828284180719) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_6080c44c56eb873e
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-185563757520451127689 : Int) * (144671390638136458534047400329830113053828284180719 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-26845766852521617126206505194796072253042032530093174661702163020828391 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G020082F00AtanDown ^ 2)) * q11EdgeS000G020082F00AtanH3) = N3.frac (-26845766852521617126206505194796072253042032530093174661702163020828391) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-26845766852521617126206505194796072253042032530093174661702163020828391 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1224290787057157732315594135488868551107181130372153472104964586680681362813 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G020082F00AtanDown ^ 2)) * q11EdgeS000G020082F00AtanH3)) = N3.frac (1224290787057157732315594135488868551107181130372153472104964586680681362813) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1224290787057157732315594135488868551107181130372153472104964586680681362813 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1224290787057157732315594135488868551107181130372153472104964586680681362813 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G020082F00AtanDown ^ 2)) * q11EdgeS000G020082F00AtanH3)) = q11EdgeS000G020082F00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G020082F00AtanDown ^ 2) 2 3 q11EdgeS000G020082F00AtanH3 q11EdgeS000G020082F00AtanH2 q11EdgeS000G020082F00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_18768afba3a931fd : q11EdgeS000G020082F00AtanH1 = N3.frac (2466837842489907148482956837560881413921045911588972165733560496104806958259923004503453299212516123) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G020082F00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G020082F00AtanH1_exact : hsum (-q11EdgeS000G020082F00AtanDown ^ 2) 1 5 = q11EdgeS000G020082F00AtanH1 := by
  have hBridge1 : q11EdgeS000G020082F00AtanDown = N3.frac (13622178883) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (13622178883 : Int) * (13622178883 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (185563757520451127689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G020082F00AtanDown * q11EdgeS000G020082F00AtanDown) = N3.frac (185563757520451127689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G020082F00AtanDown ^ 2) = (q11EdgeS000G020082F00AtanDown * q11EdgeS000G020082F00AtanDown) := pow_two q11EdgeS000G020082F00AtanDown
  have hBridge8 : (q11EdgeS000G020082F00AtanDown ^ 2) = N3.frac (185563757520451127689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G020082F00AtanDown ^ 2)) = N3.frac (-185563757520451127689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (185563757520451127689) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G020082F00AtanH1 = N3.frac (2466837842489907148482956837560881413921045911588972165733560496104806958259923004503453299212516123) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_18768afba3a931fd
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G020082F00AtanH2 = N3.frac (1224290787057157732315594135488868551107181130372153472104964586680681362813) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_8571a599fae310f4
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-185563757520451127689 : Int) * (1224290787057157732315594135488868551107181130372153472104964586680681362813 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-227183998743996683293233064951278445077811732961783555272560929856825016716830773067911199229157 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G020082F00AtanDown ^ 2)) * q11EdgeS000G020082F00AtanH2) = N3.frac (-227183998743996683293233064951278445077811732961783555272560929856825016716830773067911199229157) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-227183998743996683293233064951278445077811732961783555272560929856825016716830773067911199229157 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2466837842489907148482956837560881413921045911588972165733560496104806958259923004503453299212516123 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G020082F00AtanDown ^ 2)) * q11EdgeS000G020082F00AtanH2)) = N3.frac (2466837842489907148482956837560881413921045911588972165733560496104806958259923004503453299212516123) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2466837842489907148482956837560881413921045911588972165733560496104806958259923004503453299212516123 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2466837842489907148482956837560881413921045911588972165733560496104806958259923004503453299212516123 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G020082F00AtanDown ^ 2)) * q11EdgeS000G020082F00AtanH2)) = q11EdgeS000G020082F00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G020082F00AtanDown ^ 2) 1 4 q11EdgeS000G020082F00AtanH2 q11EdgeS000G020082F00AtanH1 q11EdgeS000G020082F00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_9875bb04e38ea3f9 : q11EdgeS000G020082F00AtanH0 = N3.frac (8947038071871892193215756504734160651429326236848467523315495900709187554279309436823114729521133530997127635222691620318093) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G020082F00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G020082F00AtanH0_exact : hsum (-q11EdgeS000G020082F00AtanDown ^ 2) 0 6 = q11EdgeS000G020082F00AtanH0 := by
  have hBridge1 : q11EdgeS000G020082F00AtanDown = N3.frac (13622178883) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (13622178883 : Int) * (13622178883 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (185563757520451127689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G020082F00AtanDown * q11EdgeS000G020082F00AtanDown) = N3.frac (185563757520451127689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G020082F00AtanDown ^ 2) = (q11EdgeS000G020082F00AtanDown * q11EdgeS000G020082F00AtanDown) := pow_two q11EdgeS000G020082F00AtanDown
  have hBridge8 : (q11EdgeS000G020082F00AtanDown ^ 2) = N3.frac (185563757520451127689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G020082F00AtanDown ^ 2)) = N3.frac (-185563757520451127689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (185563757520451127689) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G020082F00AtanH0 = N3.frac (8947038071871892193215756504734160651429326236848467523315495900709187554279309436823114729521133530997127635222691620318093) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_9875bb04e38ea3f9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G020082F00AtanH1 = N3.frac (2466837842489907148482956837560881413921045911588972165733560496104806958259923004503453299212516123) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_18768afba3a931fd
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-185563757520451127689 : Int) * (2466837842489907148482956837560881413921045911588972165733560496104806958259923004503453299212516123 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-457755699246069942003426256275493123104335304791948642738769704156456009045302568606419594544054928276855662878444229747 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G020082F00AtanDown ^ 2)) * q11EdgeS000G020082F00AtanH1) = N3.frac (-457755699246069942003426256275493123104335304791948642738769704156456009045302568606419594544054928276855662878444229747) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-457755699246069942003426256275493123104335304791948642738769704156456009045302568606419594544054928276855662878444229747 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8947038071871892193215756504734160651429326236848467523315495900709187554279309436823114729521133530997127635222691620318093 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G020082F00AtanDown ^ 2)) * q11EdgeS000G020082F00AtanH1)) = N3.frac (8947038071871892193215756504734160651429326236848467523315495900709187554279309436823114729521133530997127635222691620318093) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8947038071871892193215756504734160651429326236848467523315495900709187554279309436823114729521133530997127635222691620318093 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8947038071871892193215756504734160651429326236848467523315495900709187554279309436823114729521133530997127635222691620318093 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G020082F00AtanDown ^ 2)) * q11EdgeS000G020082F00AtanH1)) = q11EdgeS000G020082F00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G020082F00AtanDown ^ 2) 0 5 q11EdgeS000G020082F00AtanH1 q11EdgeS000G020082F00AtanH0 q11EdgeS000G020082F00AtanH1_exact hBridge33
theorem q11EdgeS000G020082F00AtanP0_exact : (q11EdgeS000G020082F00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G020082F00AtanP0 := by
  have hBridge1 : q11EdgeS000G020082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G020082F00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_edff4ef0186a678f : q11EdgeS000G020082F00AtanP1 = N3.frac (185563757520451127689) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G020082F00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G020082F00AtanP1_exact : (q11EdgeS000G020082F00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G020082F00AtanP1 := by
  have hBridge1 : q11EdgeS000G020082F00AtanP1 = N3.frac (185563757520451127689) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_edff4ef0186a678f
  have hBridge2 : q11EdgeS000G020082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G020082F00AtanDown = N3.frac (13622178883) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (13622178883 : Int) * (13622178883 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (185563757520451127689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G020082F00AtanDown * q11EdgeS000G020082F00AtanDown) = N3.frac (185563757520451127689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G020082F00AtanDown ^ 2) = (q11EdgeS000G020082F00AtanDown * q11EdgeS000G020082F00AtanDown) := pow_two q11EdgeS000G020082F00AtanDown
  have hBridge10 : (q11EdgeS000G020082F00AtanDown ^ 2) = N3.frac (185563757520451127689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (185563757520451127689 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (185563757520451127689 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G020082F00AtanP0 * (q11EdgeS000G020082F00AtanDown ^ 2)) = N3.frac (185563757520451127689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (185563757520451127689 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (185563757520451127689 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G020082F00AtanP0 * (q11EdgeS000G020082F00AtanDown ^ 2)) = q11EdgeS000G020082F00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G020082F00AtanDown ^ 2) 0 q11EdgeS000G020082F00AtanP0 q11EdgeS000G020082F00AtanP1 q11EdgeS000G020082F00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_8fca496c5b260ccc : q11EdgeS000G020082F00AtanP2 = N3.frac (34433908105108782448584511458751782480721) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G020082F00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G020082F00AtanP2_exact : (q11EdgeS000G020082F00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G020082F00AtanP2 := by
  have hBridge1 : q11EdgeS000G020082F00AtanP2 = N3.frac (34433908105108782448584511458751782480721) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_8fca496c5b260ccc
  have hBridge2 : q11EdgeS000G020082F00AtanP1 = N3.frac (185563757520451127689) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_edff4ef0186a678f
  have hBridge3 : q11EdgeS000G020082F00AtanDown = N3.frac (13622178883) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (13622178883 : Int) * (13622178883 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (185563757520451127689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G020082F00AtanDown * q11EdgeS000G020082F00AtanDown) = N3.frac (185563757520451127689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G020082F00AtanDown ^ 2) = (q11EdgeS000G020082F00AtanDown * q11EdgeS000G020082F00AtanDown) := pow_two q11EdgeS000G020082F00AtanDown
  have hBridge10 : (q11EdgeS000G020082F00AtanDown ^ 2) = N3.frac (185563757520451127689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (185563757520451127689 : Int) * (185563757520451127689 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (34433908105108782448584511458751782480721 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G020082F00AtanP1 * (q11EdgeS000G020082F00AtanDown ^ 2)) = N3.frac (34433908105108782448584511458751782480721) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (34433908105108782448584511458751782480721 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (34433908105108782448584511458751782480721 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G020082F00AtanP1 * (q11EdgeS000G020082F00AtanDown ^ 2)) = q11EdgeS000G020082F00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G020082F00AtanDown ^ 2) 1 q11EdgeS000G020082F00AtanP1 q11EdgeS000G020082F00AtanP2 q11EdgeS000G020082F00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_9486d2b7733ab139 : q11EdgeS000G020082F00AtanP3 = N3.frac (6389685374097902868898264245679110938095876429227078351783769) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G020082F00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G020082F00AtanP3_exact : (q11EdgeS000G020082F00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G020082F00AtanP3 := by
  have hBridge1 : q11EdgeS000G020082F00AtanP3 = N3.frac (6389685374097902868898264245679110938095876429227078351783769) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_9486d2b7733ab139
  have hBridge2 : q11EdgeS000G020082F00AtanP2 = N3.frac (34433908105108782448584511458751782480721) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_8fca496c5b260ccc
  have hBridge3 : q11EdgeS000G020082F00AtanDown = N3.frac (13622178883) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (13622178883 : Int) * (13622178883 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (185563757520451127689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G020082F00AtanDown * q11EdgeS000G020082F00AtanDown) = N3.frac (185563757520451127689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G020082F00AtanDown ^ 2) = (q11EdgeS000G020082F00AtanDown * q11EdgeS000G020082F00AtanDown) := pow_two q11EdgeS000G020082F00AtanDown
  have hBridge10 : (q11EdgeS000G020082F00AtanDown ^ 2) = N3.frac (185563757520451127689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (34433908105108782448584511458751782480721 : Int) * (185563757520451127689 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (6389685374097902868898264245679110938095876429227078351783769 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G020082F00AtanP2 * (q11EdgeS000G020082F00AtanDown ^ 2)) = N3.frac (6389685374097902868898264245679110938095876429227078351783769) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6389685374097902868898264245679110938095876429227078351783769 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (6389685374097902868898264245679110938095876429227078351783769 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G020082F00AtanP2 * (q11EdgeS000G020082F00AtanDown ^ 2)) = q11EdgeS000G020082F00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G020082F00AtanDown ^ 2) 2 q11EdgeS000G020082F00AtanP2 q11EdgeS000G020082F00AtanP3 q11EdgeS000G020082F00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_9173cf1158a0f34f : q11EdgeS000G020082F00AtanP4 = N3.frac (1185694027391076300701003743415076793771267489778054823082391354100755020736679841) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G020082F00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G020082F00AtanP4_exact : (q11EdgeS000G020082F00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G020082F00AtanP4 := by
  have hBridge1 : q11EdgeS000G020082F00AtanP4 = N3.frac (1185694027391076300701003743415076793771267489778054823082391354100755020736679841) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_9173cf1158a0f34f
  have hBridge2 : q11EdgeS000G020082F00AtanP3 = N3.frac (6389685374097902868898264245679110938095876429227078351783769) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_9486d2b7733ab139
  have hBridge3 : q11EdgeS000G020082F00AtanDown = N3.frac (13622178883) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (13622178883 : Int) * (13622178883 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (185563757520451127689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G020082F00AtanDown * q11EdgeS000G020082F00AtanDown) = N3.frac (185563757520451127689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G020082F00AtanDown ^ 2) = (q11EdgeS000G020082F00AtanDown * q11EdgeS000G020082F00AtanDown) := pow_two q11EdgeS000G020082F00AtanDown
  have hBridge10 : (q11EdgeS000G020082F00AtanDown ^ 2) = N3.frac (185563757520451127689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6389685374097902868898264245679110938095876429227078351783769 : Int) * (185563757520451127689 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (1185694027391076300701003743415076793771267489778054823082391354100755020736679841 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G020082F00AtanP3 * (q11EdgeS000G020082F00AtanDown ^ 2)) = N3.frac (1185694027391076300701003743415076793771267489778054823082391354100755020736679841) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1185694027391076300701003743415076793771267489778054823082391354100755020736679841 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (1185694027391076300701003743415076793771267489778054823082391354100755020736679841 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G020082F00AtanP3 * (q11EdgeS000G020082F00AtanDown ^ 2)) = q11EdgeS000G020082F00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G020082F00AtanDown ^ 2) 3 q11EdgeS000G020082F00AtanP3 q11EdgeS000G020082F00AtanP4 q11EdgeS000G020082F00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_502b54e3cb8043e0 : q11EdgeS000G020082F00AtanP5 = N3.frac (220021838992244820281537703614445519770297719377965605304991773209349425385072884070856239774203217449) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G020082F00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G020082F00AtanP5_exact : (q11EdgeS000G020082F00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G020082F00AtanP5 := by
  have hBridge1 : q11EdgeS000G020082F00AtanP5 = N3.frac (220021838992244820281537703614445519770297719377965605304991773209349425385072884070856239774203217449) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_502b54e3cb8043e0
  have hBridge2 : q11EdgeS000G020082F00AtanP4 = N3.frac (1185694027391076300701003743415076793771267489778054823082391354100755020736679841) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_9173cf1158a0f34f
  have hBridge3 : q11EdgeS000G020082F00AtanDown = N3.frac (13622178883) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (13622178883 : Int) * (13622178883 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (185563757520451127689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G020082F00AtanDown * q11EdgeS000G020082F00AtanDown) = N3.frac (185563757520451127689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G020082F00AtanDown ^ 2) = (q11EdgeS000G020082F00AtanDown * q11EdgeS000G020082F00AtanDown) := pow_two q11EdgeS000G020082F00AtanDown
  have hBridge10 : (q11EdgeS000G020082F00AtanDown ^ 2) = N3.frac (185563757520451127689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1185694027391076300701003743415076793771267489778054823082391354100755020736679841 : Int) * (185563757520451127689 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (220021838992244820281537703614445519770297719377965605304991773209349425385072884070856239774203217449 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G020082F00AtanP4 * (q11EdgeS000G020082F00AtanDown ^ 2)) = N3.frac (220021838992244820281537703614445519770297719377965605304991773209349425385072884070856239774203217449) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (220021838992244820281537703614445519770297719377965605304991773209349425385072884070856239774203217449 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (220021838992244820281537703614445519770297719377965605304991773209349425385072884070856239774203217449 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G020082F00AtanP4 * (q11EdgeS000G020082F00AtanDown ^ 2)) = q11EdgeS000G020082F00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G020082F00AtanDown ^ 2) 4 q11EdgeS000G020082F00AtanP4 q11EdgeS000G020082F00AtanP5 q11EdgeS000G020082F00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_54adc4c792bdb0aa : q11EdgeS000G020082F00AtanP6 = N3.frac (40828079179960656934953342060944426433503843851212193034700471190457276047918943206718883641526675681610635145784131845361) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS000G020082F00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G020082F00AtanP6_exact : (q11EdgeS000G020082F00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G020082F00AtanP6 := by
  have hBridge1 : q11EdgeS000G020082F00AtanP6 = N3.frac (40828079179960656934953342060944426433503843851212193034700471190457276047918943206718883641526675681610635145784131845361) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_54adc4c792bdb0aa
  have hBridge2 : q11EdgeS000G020082F00AtanP5 = N3.frac (220021838992244820281537703614445519770297719377965605304991773209349425385072884070856239774203217449) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_502b54e3cb8043e0
  have hBridge3 : q11EdgeS000G020082F00AtanDown = N3.frac (13622178883) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (13622178883 : Int) * (13622178883 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (185563757520451127689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G020082F00AtanDown * q11EdgeS000G020082F00AtanDown) = N3.frac (185563757520451127689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G020082F00AtanDown ^ 2) = (q11EdgeS000G020082F00AtanDown * q11EdgeS000G020082F00AtanDown) := pow_two q11EdgeS000G020082F00AtanDown
  have hBridge10 : (q11EdgeS000G020082F00AtanDown ^ 2) = N3.frac (185563757520451127689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (220021838992244820281537703614445519770297719377965605304991773209349425385072884070856239774203217449 : Int) * (185563757520451127689 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (40828079179960656934953342060944426433503843851212193034700471190457276047918943206718883641526675681610635145784131845361 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G020082F00AtanP5 * (q11EdgeS000G020082F00AtanDown ^ 2)) = N3.frac (40828079179960656934953342060944426433503843851212193034700471190457276047918943206718883641526675681610635145784131845361) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (40828079179960656934953342060944426433503843851212193034700471190457276047918943206718883641526675681610635145784131845361 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (40828079179960656934953342060944426433503843851212193034700471190457276047918943206718883641526675681610635145784131845361 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G020082F00AtanP5 * (q11EdgeS000G020082F00AtanDown ^ 2)) = q11EdgeS000G020082F00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G020082F00AtanDown ^ 2) 5 q11EdgeS000G020082F00AtanP5 q11EdgeS000G020082F00AtanP6 q11EdgeS000G020082F00AtanP5_exact hBridge19
def q11EdgeS000G020082F00AtanSeries : QI := ⟨((1915441399496150347377818335844889987294385524607427762691777814484787996604234716651956504824752917974111441577841719002943864023547687149450589525330669035477 : Rat) / (45045 * 2 ^ 520)), ((1915441399636769510826806060147542442784701154843294599237074497205082008383619858883055871106121979472057463877739703561353449348229933263239321862491992530987 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS000G020082F00AtanShifted : QI := ⟨((1915441399496150347377818335844889987294385524607427762691777814484787996604234716651956504824752917974111441577841719002943864023547687149450589525330669035477 : Rat) / (45045 * 2 ^ 520)), ((1915441399636769510826806060147542442784701154843294599237074497205082008383619858883055871106121979472057463877739703561353449348229933263239321862491992530987 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS000G020082F00AtanPositive : QI := ⟨((4595740450343802848388796796020094644183114400256567833412176473856460190625765940513117981549214340500886515256834189599640877703682145757155478023528851397914913786517093057 : Rat) / (859165191650390625 * 2 ^ 520)), ((4595740450346484946095058426093720413646056808512572552769191148337998619737147836694770648557075241449746641176822555452584114363519017557377762954917313732487772458867655999 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS000G020082F00AtanValue : QI := ⟨((107092959013 : Rat) / 68719476736), ((856743672105 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_267fe18b798fe74b : q11EdgeS000G020082F00AtanSeries.lo = N3.frac (1915441399496150347377818335844889987294385524607427762691777814484787996604234716651956504824752917974111441577841719002943864023547687149450589525330669035477) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G020082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_9d0da3472ac15a58 : q11EdgeS000G020082F00AtanSeries.hi = N3.frac (1915441399636769510826806060147542442784701154843294599237074497205082008383619858883055871106121979472057463877739703561353449348229933263239321862491992530987) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G020082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G020082F00AtanSeries_exact : atser q11EdgeS000G020082F00AtanRatio = q11EdgeS000G020082F00AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G020082F00AtanRatio q11EdgeS000G020082F00AtanDown q11EdgeS000G020082F00AtanUp q11EdgeS000G020082F00AtanH0 q11EdgeS000G020082F00AtanP6 q11EdgeS000G020082F00AtanSeries
    q11EdgeS000G020082F00AtanDown_exact q11EdgeS000G020082F00AtanUp_exact q11EdgeS000G020082F00AtanH0_exact q11EdgeS000G020082F00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G020082F00AtanDown = N3.frac (13622178883) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G020082F00AtanUp = N3.frac (3405544721) (274877906944) := rfl
  have hBridge6 : q11EdgeS000G020082F00AtanH0 = N3.frac (8947038071871892193215756504734160651429326236848467523315495900709187554279309436823114729521133530997127635222691620318093) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_9875bb04e38ea3f9
  have hBridge7 : q11EdgeS000G020082F00AtanP6 = N3.frac (40828079179960656934953342060944426433503843851212193034700471190457276047918943206718883641526675681610635145784131845361) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_54adc4c792bdb0aa
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (13622178883 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13622178883 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G020082F00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (13622178883 : Int) * (8947038071871892193215756504734160651429326236848467523315495900709187554279309436823114729521133530997127635222691620318093 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (121878153088050326115676234121659572754630091630515050767019658405313759425990025294114456074769041888172298006186276792718180207430119 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G020082F00AtanDown * q11EdgeS000G020082F00AtanH0) = N3.frac (121878153088050326115676234121659572754630091630515050767019658405313759425990025294114456074769041888172298006186276792718180207430119) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (13622178883 : Int) * (40828079179960656934953342060944426433503843851212193034700471190457276047918943206718883641526675681610635145784131845361 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (556167398038712017670128920812872864799023065409312129909416444880796976893663124246242280458938823351226025511118227300364435711763 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G020082F00AtanDown * q11EdgeS000G020082F00AtanP6) = N3.frac (556167398038712017670128920812872864799023065409312129909416444880796976893663124246242280458938823351226025511118227300364435711763) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (556167398038712017670128920812872864799023065409312129909416444880796976893663124246242280458938823351226025511118227300364435711763 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (556167398038712017670128920812872864799023065409312129909416444880796976893663124246242280458938823351226025511118227300364435711763 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G020082F00AtanDown * q11EdgeS000G020082F00AtanP6) / (13 : Rat)) = N3.frac (556167398038712017670128920812872864799023065409312129909416444880796976893663124246242280458938823351226025511118227300364435711763) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((121878153088050326115676234121659572754630091630515050767019658405313759425990025294114456074769041888172298006186276792718180207430119 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (556167398038712017670128920812872864799023065409312129909416444880796976893663124246242280458938823351226025511118227300364435711763 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (1915441399496150347377818335844889987294385524607427762691777814484787996604234716651956504824752917974111441577841719002943864023547687149450589525330669035477 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G020082F00AtanDown * q11EdgeS000G020082F00AtanH0) - ((q11EdgeS000G020082F00AtanDown * q11EdgeS000G020082F00AtanP6) / (13 : Rat))) = N3.frac (1915441399496150347377818335844889987294385524607427762691777814484787996604234716651956504824752917974111441577841719002943864023547687149450589525330669035477) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((121878153088050326115676234121659572754630091630515050767019658405313759425990025294114456074769041888172298006186276792718180207430119 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (556167398038712017670128920812872864799023065409312129909416444880796976893663124246242280458938823351226025511118227300364435711763 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (1915441399496150347377822190084958395568667978600848995900730871714631283137294988907919528747802791059562468036845299448989688019904479198765781050870151553067 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G020082F00AtanDown * q11EdgeS000G020082F00AtanH0) + ((q11EdgeS000G020082F00AtanDown * q11EdgeS000G020082F00AtanP6) / (13 : Rat))) = N3.frac (1915441399496150347377822190084958395568667978600848995900730871714631283137294988907919528747802791059562468036845299448989688019904479198765781050870151553067) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((3405544721 : Int) * 1099511627776 - (13622178883 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS000G020082F00AtanUp - q11EdgeS000G020082F00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((1915441399496150347377822190084958395568667978600848995900730871714631283137294988907919528747802791059562468036845299448989688019904479198765781050870151553067 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (1915441399636769510826806060147542442784701154843294599237074497205082008383619858883055871106121979472057463877739703561353449348229933263239321862491992530987 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G020082F00AtanDown * q11EdgeS000G020082F00AtanH0) + ((q11EdgeS000G020082F00AtanDown * q11EdgeS000G020082F00AtanP6) / (13 : Rat))) + (q11EdgeS000G020082F00AtanUp - q11EdgeS000G020082F00AtanDown)) = N3.frac (1915441399636769510826806060147542442784701154843294599237074497205082008383619858883055871106121979472057463877739703561353449348229933263239321862491992530987) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G020082F00AtanSeries.lo = N3.frac (1915441399496150347377818335844889987294385524607427762691777814484787996604234716651956504824752917974111441577841719002943864023547687149450589525330669035477) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_267fe18b798fe74b
  have hBridge52 : q11EdgeS000G020082F00AtanSeries.hi = N3.frac (1915441399636769510826806060147542442784701154843294599237074497205082008383619858883055871106121979472057463877739703561353449348229933263239321862491992530987) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9d0da3472ac15a58
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (1915441399496150347377818335844889987294385524607427762691777814484787996604234716651956504824752917974111441577841719002943864023547687149450589525330669035477 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (1915441399496150347377818335844889987294385524607427762691777814484787996604234716651956504824752917974111441577841719002943864023547687149450589525330669035477 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G020082F00AtanDown * q11EdgeS000G020082F00AtanH0) - ((q11EdgeS000G020082F00AtanDown * q11EdgeS000G020082F00AtanP6) / (13 : Rat))) = q11EdgeS000G020082F00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (1915441399636769510826806060147542442784701154843294599237074497205082008383619858883055871106121979472057463877739703561353449348229933263239321862491992530987 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (1915441399636769510826806060147542442784701154843294599237074497205082008383619858883055871106121979472057463877739703561353449348229933263239321862491992530987 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G020082F00AtanDown * q11EdgeS000G020082F00AtanH0) + ((q11EdgeS000G020082F00AtanDown * q11EdgeS000G020082F00AtanP6) / (13 : Rat))) + (q11EdgeS000G020082F00AtanUp - q11EdgeS000G020082F00AtanDown)) = q11EdgeS000G020082F00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_fc7497b4d360b916 : q11EdgeS000G020082F00AtanShifted.lo = N3.frac (1915441399496150347377818335844889987294385524607427762691777814484787996604234716651956504824752917974111441577841719002943864023547687149450589525330669035477) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G020082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_2d86d33d73492007 : q11EdgeS000G020082F00AtanShifted.hi = N3.frac (1915441399636769510826806060147542442784701154843294599237074497205082008383619858883055871106121979472057463877739703561353449348229933263239321862491992530987) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G020082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G020082F00AtanShifted_exact : atanS q11EdgeS000G020082F00AtanReduced = q11EdgeS000G020082F00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G020082F00AtanReduced q11EdgeS000G020082F00AtanRatio q11EdgeS000G020082F00AtanIndex q11EdgeS000G020082F00AtanSeries q11EdgeS000G020082F00AtanShifted
    q11EdgeS000G020082F00AtanIndex_exact q11EdgeS000G020082F00AtanRatio_exact q11EdgeS000G020082F00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G020082F00AtanSeries.lo = N3.frac (1915441399496150347377818335844889987294385524607427762691777814484787996604234716651956504824752917974111441577841719002943864023547687149450589525330669035477) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_267fe18b798fe74b
  have hBridge5 : q11EdgeS000G020082F00AtanSeries.hi = N3.frac (1915441399636769510826806060147542442784701154843294599237074497205082008383619858883055871106121979472057463877739703561353449348229933263239321862491992530987) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9d0da3472ac15a58
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (1915441399496150347377818335844889987294385524607427762691777814484787996604234716651956504824752917974111441577841719002943864023547687149450589525330669035477 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (1915441399496150347377818335844889987294385524607427762691777814484787996604234716651956504824752917974111441577841719002943864023547687149450589525330669035477 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G020082F00AtanSeries.lo) = N3.frac (1915441399496150347377818335844889987294385524607427762691777814484787996604234716651956504824752917974111441577841719002943864023547687149450589525330669035477) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (1915441399636769510826806060147542442784701154843294599237074497205082008383619858883055871106121979472057463877739703561353449348229933263239321862491992530987 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (1915441399636769510826806060147542442784701154843294599237074497205082008383619858883055871106121979472057463877739703561353449348229933263239321862491992530987 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G020082F00AtanSeries.hi) = N3.frac (1915441399636769510826806060147542442784701154843294599237074497205082008383619858883055871106121979472057463877739703561353449348229933263239321862491992530987) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G020082F00AtanShifted.lo = N3.frac (1915441399496150347377818335844889987294385524607427762691777814484787996604234716651956504824752917974111441577841719002943864023547687149450589525330669035477) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fc7497b4d360b916
  have hBridge17 : q11EdgeS000G020082F00AtanShifted.hi = N3.frac (1915441399636769510826806060147542442784701154843294599237074497205082008383619858883055871106121979472057463877739703561353449348229933263239321862491992530987) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2d86d33d73492007
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (1915441399496150347377818335844889987294385524607427762691777814484787996604234716651956504824752917974111441577841719002943864023547687149450589525330669035477 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (1915441399496150347377818335844889987294385524607427762691777814484787996604234716651956504824752917974111441577841719002943864023547687149450589525330669035477 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G020082F00AtanSeries.lo) = q11EdgeS000G020082F00AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (1915441399636769510826806060147542442784701154843294599237074497205082008383619858883055871106121979472057463877739703561353449348229933263239321862491992530987 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (1915441399636769510826806060147542442784701154843294599237074497205082008383619858883055871106121979472057463877739703561353449348229933263239321862491992530987 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G020082F00AtanSeries.hi) = q11EdgeS000G020082F00AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G020082F00AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_b11a73e9b7113a7d : q11EdgeS000G020082F00AtanPositive.lo = N3.frac (4595740450343802848388796796020094644183114400256567833412176473856460190625765940513117981549214340500886515256834189599640877703682145757155478023528851397914913786517093057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G020082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_88638025dcfc6eb6 : q11EdgeS000G020082F00AtanPositive.hi = N3.frac (4595740450346484946095058426093720413646056808512572552769191148337998619737147836694770648557075241449746641176822555452584114363519017557377762954917313732487772458867655999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G020082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G020082F00AtanPositive_exact : atanP q11EdgeS000G020082F00AtanMagnitude = q11EdgeS000G020082F00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G020082F00AtanMagnitude q11EdgeS000G020082F00AtanReduced q11EdgeS000G020082F00AtanShifted q11EdgeS000G020082F00AtanPositive
    q11EdgeS000G020082F00AtanReduced_exact q11EdgeS000G020082F00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G020082F00AtanMagnitude = N3.frac (4844144154336993396983) (60015552850000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (60015552850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 60015552849999999999 rfl
  have hInt7 : (1 : Int) * 60015552850000000000 < (4844144154336993396983 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4784128601486993396982 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G020082F00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G020082F00AtanShifted.lo = N3.frac (1915441399496150347377818335844889987294385524607427762691777814484787996604234716651956504824752917974111441577841719002943864023547687149450589525330669035477) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fc7497b4d360b916
  have hBridge24 : q11EdgeS000G020082F00AtanShifted.hi = N3.frac (1915441399636769510826806060147542442784701154843294599237074497205082008383619858883055871106121979472057463877739703561353449348229933263239321862491992530987) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2d86d33d73492007
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (1915441399636769510826806060147542442784701154843294599237074497205082008383619858883055871106121979472057463877739703561353449348229933263239321862491992530987 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4595740450343802848388796796020094644183114400256567833412176473856460190625765940513117981549214340500886515256834189599640877703682145757155478023528851397914913786517093057 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G020082F00AtanShifted.hi) = N3.frac (4595740450343802848388796796020094644183114400256567833412176473856460190625765940513117981549214340500886515256834189599640877703682145757155478023528851397914913786517093057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (1915441399496150347377818335844889987294385524607427762691777814484787996604234716651956504824752917974111441577841719002943864023547687149450589525330669035477 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4595740450346484946095058426093720413646056808512572552769191148337998619737147836694770648557075241449746641176822555452584114363519017557377762954917313732487772458867655999 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G020082F00AtanShifted.lo) = N3.frac (4595740450346484946095058426093720413646056808512572552769191148337998619737147836694770648557075241449746641176822555452584114363519017557377762954917313732487772458867655999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G020082F00AtanPositive.lo = N3.frac (4595740450343802848388796796020094644183114400256567833412176473856460190625765940513117981549214340500886515256834189599640877703682145757155478023528851397914913786517093057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b11a73e9b7113a7d
  have hBridge46 : q11EdgeS000G020082F00AtanPositive.hi = N3.frac (4595740450346484946095058426093720413646056808512572552769191148337998619737147836694770648557075241449746641176822555452584114363519017557377762954917313732487772458867655999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_88638025dcfc6eb6
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4595740450343802848388796796020094644183114400256567833412176473856460190625765940513117981549214340500886515256834189599640877703682145757155478023528851397914913786517093057 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4595740450343802848388796796020094644183114400256567833412176473856460190625765940513117981549214340500886515256834189599640877703682145757155478023528851397914913786517093057 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G020082F00AtanShifted.hi) = q11EdgeS000G020082F00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4595740450346484946095058426093720413646056808512572552769191148337998619737147836694770648557075241449746641176822555452584114363519017557377762954917313732487772458867655999 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4595740450346484946095058426093720413646056808512572552769191148337998619737147836694770648557075241449746641176822555452584114363519017557377762954917313732487772458867655999 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G020082F00AtanShifted.lo) = q11EdgeS000G020082F00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G020082F00AtanValue_exact : atanI q11EdgeS000G020082F00AtanArgument = q11EdgeS000G020082F00AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G020082F00AtanArgument q11EdgeS000G020082F00AtanMagnitude q11EdgeS000G020082F00AtanPositive q11EdgeS000G020082F00AtanValue
    q11EdgeS000G020082F00AtanMagnitude_exact q11EdgeS000G020082F00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G020082F00AtanArgument = N3.frac (4844144154336993396983) (60015552850000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (60015552850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 60015552849999999999 rfl
  have hInt7 : (0 : Int) * 60015552850000000000 ≤ (4844144154336993396983 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4844144154336993396983 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G020082F00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G020082F00AtanPositive.lo = N3.frac (4595740450343802848388796796020094644183114400256567833412176473856460190625765940513117981549214340500886515256834189599640877703682145757155478023528851397914913786517093057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b11a73e9b7113a7d
  have hBridge10 : q11EdgeS000G020082F00AtanPositive.hi = N3.frac (4595740450346484946095058426093720413646056808512572552769191148337998619737147836694770648557075241449746641176822555452584114363519017557377762954917313732487772458867655999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_88638025dcfc6eb6
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1713487344208 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4595740450343802848388796796020094644183114400256567833412176473856460190625765940513117981549214340500886515256834189599640877703682145757155478023528851397914913786517093057 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 736808514924611270126073480966322194457676847046632308744010621577951061522689312275683894859571328127878435704826287994308331689612573118679247143911962560112748749737951232 rfl
  have hInt13 : (4595740450343802848388796796020094644183114400256567833412176473856460190625765940513117981549214340500886515256834189599640877703682145757155478023528851397914913786517093057 : Int) * 1099511627776 < ((1713487344208 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2212189083729022940568809116905661881774295972233564760101486571939855875658281994218654131316835727049355378025692579977895494732575577483064423361356875839887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS000G020082F00AtanPositive.lo) = N3.frac (1713487344208) 1099511627776 := root129_rdn_cert (1713487344208 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1713487344210 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4595740450346484946095058426093720413646056808512572552769191148337998619737147836694770648557075241449746641176822555452584114363519017557377762954917313732487772458867655999 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 736808531136977849414615391554658730326994334335696063013600481013638003808080893446176458750264254977382295926140200409340620953660406057940273910512084665878453218101428223 rfl
  have hInt17 : (4595740450346484946095058426093720413646056808512572552769191148337998619737147836694770648557075241449746641176822555452584114363519017557377762954917313732487772458867655999 : Int) * 1099511627776 ≤ (1713487344210 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2212189067516656361280267206317325345904978484944501005831896712504168933372890413048161567426142800199851517804378667562863205468527744543803396594756753734121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS000G020082F00AtanPositive.hi) = N3.frac (1713487344210) 1099511627776 := root129_rup_cert (1713487344210 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G020082F00AtanValue.lo = N3.frac (107092959013) (68719476736) := rfl
  have hBridge20 : q11EdgeS000G020082F00AtanValue.hi = N3.frac (856743672105) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1713487344208 : Int) * 68719476736 = (107092959013 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G020082F00AtanPositive.lo) = q11EdgeS000G020082F00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1713487344210 : Int) * 549755813888 = (856743672105 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G020082F00AtanPositive.hi) = q11EdgeS000G020082F00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G020082F00 : EV := ⟨⟨((137512875917 : Rat) / 549755813888), ((137512875919 : Rat) / 549755813888)⟩, ⟨((2345861867681 : Rat) / 2199023255552), ((2345861867683 : Rat) / 2199023255552)⟩, ⟨((107092959013 : Rat) / 68719476736), ((856743672105 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS000G020082F00AtU_exact : edge q11EdgeS000G020082F00U q11EdgeS000G020082Y = q11EdgeS000G020082F00 := by
  refine q11Edge082_exact q11EdgeS000G020082F00U q11EdgeS000G020082Y q11EdgeS000G020082F00LogArgument q11EdgeS000G020082F00AtanArgument q11EdgeS000G020082F00LogValue q11EdgeS000G020082F00AtanValue q11EdgeS000G020082F00
    q11EdgeS000G020082F00LogArgument_exact q11EdgeS000G020082F00AtanArgument_exact q11EdgeS000G020082F00LogValue_exact q11EdgeS000G020082F00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G020082F00U = N3.frac (14532432463010980190949) (5001236315068554005000) := rfl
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
  have hInt18 : (0 : Int) * 5001236315068554005000 ≤ (14532432463010980190949 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14532432463010980190949 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G020082F00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1000247263013710801 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1000247263013710800 rfl
  have hInt22 : (0 : Int) * 1000247263013710801 ≤ (36009331710000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 36009331710000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G020082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G020082F00LogValue.lo = N3.frac (2345861867681) (1099511627776) := rfl
  have hBridge25 : q11EdgeS000G020082F00LogValue.hi = N3.frac (2345861867683) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (2345861867681 : Int) * (2199023255552 : Int) = (2345861867681 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G020082F00LogValue.lo) = N3.frac (2345861867681) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (2345861867683 : Int) * (2199023255552 : Int) = (2345861867683 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G020082F00LogValue.hi) = N3.frac (2345861867683) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G020082F00AtanValue.lo = N3.frac (107092959013) (68719476736) := rfl
  have hBridge37 : q11EdgeS000G020082F00AtanValue.hi = N3.frac (856743672105) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((2345861867681 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (146838612129 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G020082F00LogValue.lo) - (1 : Rat)) = N3.frac (146838612129) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5001236315068554005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (10997834963346939622136228085760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (14532432463010980190949 : Int) * (146838612129 : Int) * (10997834963346939622136228085760000 : Int) = (2133922213726957459726862567420421 : Int) * 5001236315068554005000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS000G020082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G020082F00LogValue.lo) - (1 : Rat))) = N3.frac (2133922213726957459726862567420421) (10997834963346939622136228085760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1000247263013710801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (537003660319674786237120512 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (36009331710000000 : Int) * (107092959013 : Int) * (537003660319674786237120512 : Int) = (30127702225816806267421875 : Int) * 1000247263013710801 * 68719476736 := rfl
  have hBridge52 : (q11EdgeS000G020082Y * q11EdgeS000G020082F00AtanValue.lo) = N3.frac (30127702225816806267421875) (537003660319674786237120512) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (10997834963346939622136228085760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (537003660319674786237120512 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (10997834963346939622136228085760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((2133922213726957459726862567420421 : Int) * 537003660319674786237120512 + (30127702225816806267421875 : Int) * 10997834963346939622136228085760000) * (10997834963346939622136228085760000 : Int) = (2750937555311685652083662567420421 : Int) * 10997834963346939622136228085760000 * 537003660319674786237120512 := rfl
  have hBridge57 : ((q11EdgeS000G020082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G020082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS000G020082Y * q11EdgeS000G020082F00AtanValue.lo)) = N3.frac (2750937555311685652083662567420421) (10997834963346939622136228085760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((2345861867683 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (146838612131 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G020082F00LogValue.hi) - (1 : Rat)) = N3.frac (146838612131) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5001236315068554005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (10997834963346939622136228085760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (14532432463010980190949 : Int) * (146838612131 : Int) * (10997834963346939622136228085760000 : Int) = (2133922213756022324652884527802319 : Int) * 5001236315068554005000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS000G020082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G020082F00LogValue.hi) - (1 : Rat))) = N3.frac (2133922213756022324652884527802319) (10997834963346939622136228085760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1000247263013710801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (148138940777841320341274624 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (36009331710000000 : Int) * (856743672105 : Int) * (148138940777841320341274624 : Int) = (8311090269200543898046875 : Int) * 1000247263013710801 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS000G020082Y * q11EdgeS000G020082F00AtanValue.hi) = N3.frac (8311090269200543898046875) (148138940777841320341274624) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (10997834963346939622136228085760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (148138940777841320341274624 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (10997834963346939622136228085760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((2133922213756022324652884527802319 : Int) * 148138940777841320341274624 + (8311090269200543898046875 : Int) * 10997834963346939622136228085760000) * (10997834963346939622136228085760000 : Int) = (2750937555341470703643884527802319 : Int) * 10997834963346939622136228085760000 * 148138940777841320341274624 := rfl
  have hBridge77 : ((q11EdgeS000G020082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G020082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS000G020082Y * q11EdgeS000G020082F00AtanValue.hi)) = N3.frac (2750937555341470703643884527802319) (10997834963346939622136228085760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (10997834963346939622136228085760000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (275025751834 : Int) * 10997834963346939622136228085760000 ≤ (2750937555311685652083662567420421 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10137623795911837185295809769373696 rfl
  have hInt80 : (2750937555311685652083662567420421 : Int) * 1099511627776 < ((275025751834 : Int)+1) * 10997834963346939622136228085760000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 860211167435102436840418316386303 rfl
  have hBridge81 : (rdn ((q11EdgeS000G020082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G020082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS000G020082Y * q11EdgeS000G020082F00AtanValue.lo))) = N3.frac (275025751834) 1099511627776 := root129_rdn_cert (275025751834 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (10997834963346939622136228085760000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((275025751838 : Int)-1) * 10997834963346939622136228085760000 < (2750937555341470703643884527802319 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9893129430242754470249578096492543 rfl
  have hInt84 : (2750937555341470703643884527802319 : Int) * 1099511627776 ≤ (275025751838 : Int) * 10997834963346939622136228085760000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1104705533104185151886649989267456 rfl
  have hBridge85 : (rup ((q11EdgeS000G020082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G020082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS000G020082Y * q11EdgeS000G020082F00AtanValue.hi))) = N3.frac (275025751838) 1099511627776 := root129_rup_cert (275025751838 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G020082F00.g.lo = N3.frac (137512875917) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (275025751834 : Int) * 549755813888 = (137512875917 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G020082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G020082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS000G020082Y * q11EdgeS000G020082F00AtanValue.lo))) = q11EdgeS000G020082F00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G020082F00.g.hi = N3.frac (137512875919) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (275025751838 : Int) * 549755813888 = (137512875919 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G020082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G020082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS000G020082Y * q11EdgeS000G020082F00AtanValue.hi))) = q11EdgeS000G020082F00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G020082F00.l.lo = N3.frac (2345861867681) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (2345861867681 : Int) * 2199023255552 = (2345861867681 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G020082F00LogValue.lo) = q11EdgeS000G020082F00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G020082F00.l.hi = N3.frac (2345861867683) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (2345861867683 : Int) * 2199023255552 = (2345861867683 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G020082F00LogValue.hi) = q11EdgeS000G020082F00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G020082F00.a.lo = N3.frac (107092959013) (68719476736) := rfl
  have hInt107 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (107092959013 : Int) * 68719476736 = (107092959013 : Int) * 68719476736 := rfl
  have hBridge110 : q11EdgeS000G020082F00AtanValue.lo = q11EdgeS000G020082F00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G020082F00.a.hi = N3.frac (856743672105) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (856743672105 : Int) * 549755813888 = (856743672105 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS000G020082F00AtanValue.hi = q11EdgeS000G020082F00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G020082F00_exact : edge (q11EdgeS000G020082X + frequencyEdge 0) q11EdgeS000G020082Y = q11EdgeS000G020082F00 := by
  rw [q11EdgeS000G020082F00U_exact]
  exact q11EdgeS000G020082F00AtU_exact

end Li2Lean.P0.Q11Data
end
