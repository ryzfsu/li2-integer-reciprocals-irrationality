/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S003G000.Coordinates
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
def q11EdgeS003G000082P08U : Rat := ((5721856029314330005799 : Rat) / 5042953842797936005000)
def q11EdgeS003G000082P08LogArgument : Rat := ((33865907655284031937754529576887599373628401 : Rat) / 25431383460590469848806464288075360025000000)
def q11EdgeS003G000082P08AtanArgument : Rat := ((5721856029314330005799 : Rat) / 1061259268550000000000)
theorem q11EdgeS003G000082P08U_exact : q11EdgeS003G000082X - pinnedEdge 8 = q11EdgeS003G000082P08U := by
  have hBridge1 : q11EdgeS003G000082X = N3.frac (12025548332811750012049) (5042953842797936005000) := rfl
  have hBridge2 : pinnedEdge 8 = N3.frac (40) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5042953842797936005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5042953842797936005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12025548332811750012049 : Int) * 32 - (40 : Int) * 5042953842797936005000) * (5042953842797936005000 : Int) = (5721856029314330005799 : Int) * 5042953842797936005000 * 32 := rfl
  have hBridge7 : (q11EdgeS003G000082X - pinnedEdge 8) = N3.frac (5721856029314330005799) (5042953842797936005000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G000082P08U = N3.frac (5721856029314330005799) (5042953842797936005000) := rfl
  have hInt9 : (5042953842797936005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5042953842797936005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (5721856029314330005799 : Int) * 5042953842797936005000 = (5721856029314330005799 : Int) * 5042953842797936005000 := rfl
  have hBridge12 : (q11EdgeS003G000082X - pinnedEdge 8) = q11EdgeS003G000082P08U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G000082P08LogArgument_exact : q11EdgeS003G000082P08U ^ 2 + q11EdgeS003G000082Y ^ 2 = q11EdgeS003G000082P08LogArgument := by
  have hBridge1 : q11EdgeS003G000082P08U = N3.frac (5721856029314330005799) (5042953842797936005000) := rfl
  have hInt2 : (5042953842797936005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5042953842797936005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25431383460590469848806464288075360025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5721856029314330005799 : Int) * (5721856029314330005799 : Int) * (25431383460590469848806464288075360025000000 : Int) = (32739636420200750918652029576887599373628401 : Int) * 5042953842797936005000 * 5042953842797936005000 := rfl
  have hBridge6 : (q11EdgeS003G000082P08U * q11EdgeS003G000082P08U) = N3.frac (32739636420200750918652029576887599373628401) (25431383460590469848806464288075360025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G000082P08U ^ 2) = (q11EdgeS003G000082P08U * q11EdgeS003G000082P08U) := pow_two q11EdgeS003G000082P08U
  have hBridge8 : (q11EdgeS003G000082P08U ^ 2) = N3.frac (32739636420200750918652029576887599373628401) (25431383460590469848806464288075360025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G000082Y = N3.frac (212251853710000000) (1008590768559587201) := rfl
  have hInt10 : (1008590768559587201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1008590768559587201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1017255338423618793952258571523014401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (212251853710000000 : Int) * (212251853710000000 : Int) * (1017255338423618793952258571523014401 : Int) = (45050849403331240764100000000000000 : Int) * 1008590768559587201 * 1008590768559587201 := rfl
  have hBridge14 : (q11EdgeS003G000082Y * q11EdgeS003G000082Y) = N3.frac (45050849403331240764100000000000000) (1017255338423618793952258571523014401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS003G000082Y ^ 2) = (q11EdgeS003G000082Y * q11EdgeS003G000082Y) := pow_two q11EdgeS003G000082Y
  have hBridge16 : (q11EdgeS003G000082Y ^ 2) = N3.frac (45050849403331240764100000000000000) (1017255338423618793952258571523014401) := hBridge15.trans hBridge14
  have hInt17 : (25431383460590469848806464288075360025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1017255338423618793952258571523014401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25431383460590469848806464288075360025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((32739636420200750918652029576887599373628401 : Int) * 1017255338423618793952258571523014401 + (45050849403331240764100000000000000 : Int) * 25431383460590469848806464288075360025000000) * (25431383460590469848806464288075360025000000 : Int) = (33865907655284031937754529576887599373628401 : Int) * 25431383460590469848806464288075360025000000 * 1017255338423618793952258571523014401 := rfl
  have hBridge21 : ((q11EdgeS003G000082P08U ^ 2) + (q11EdgeS003G000082Y ^ 2)) = N3.frac (33865907655284031937754529576887599373628401) (25431383460590469848806464288075360025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G000082P08LogArgument = N3.frac (33865907655284031937754529576887599373628401) (25431383460590469848806464288075360025000000) := rfl
  have hInt23 : (25431383460590469848806464288075360025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25431383460590469848806464288075360025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (33865907655284031937754529576887599373628401 : Int) * 25431383460590469848806464288075360025000000 = (33865907655284031937754529576887599373628401 : Int) * 25431383460590469848806464288075360025000000 := rfl
  have hBridge26 : ((q11EdgeS003G000082P08U ^ 2) + (q11EdgeS003G000082Y ^ 2)) = q11EdgeS003G000082P08LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G000082P08AtanArgument_exact : q11EdgeS003G000082P08U / q11EdgeS003G000082Y = q11EdgeS003G000082P08AtanArgument := by
  have hBridge1 : q11EdgeS003G000082P08U = N3.frac (5721856029314330005799) (5042953842797936005000) := rfl
  have hBridge2 : q11EdgeS003G000082Y = N3.frac (212251853710000000) (1008590768559587201) := rfl
  have hInt3 : (5042953842797936005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1008590768559587201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1061259268550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (212251853710000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (5721856029314330005799 : Int) * 1008590768559587201 * (1061259268550000000000 : Int) = (5721856029314330005799 : Int) * 5042953842797936005000 * (212251853710000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G000082P08U / q11EdgeS003G000082Y) = N3.frac (5721856029314330005799) (1061259268550000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G000082P08AtanArgument = N3.frac (5721856029314330005799) (1061259268550000000000) := rfl
  have hInt10 : (1061259268550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1061259268550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5721856029314330005799 : Int) * 1061259268550000000000 = (5721856029314330005799 : Int) * 1061259268550000000000 := rfl
  have hBridge13 : (q11EdgeS003G000082P08U / q11EdgeS003G000082Y) = q11EdgeS003G000082P08AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G000082P08LogK : Int := 0
def q11EdgeS003G000082P08LogDown : Rat := ((1464173559801 : Rat) / 1099511627776)
def q11EdgeS003G000082P08LogUp : Rat := ((732086779901 : Rat) / 549755813888)
def q11EdgeS003G000082P08LogY : Rat := ((364661932025 : Rat) / 2563685187577)
theorem q11EdgeS003G000082P08LogK_exact : logRed q11EdgeS003G000082P08LogArgument = q11EdgeS003G000082P08LogK := by
  have hBridge1 : q11EdgeS003G000082P08LogArgument = N3.frac (33865907655284031937754529576887599373628401) (25431383460590469848806464288075360025000000) := rfl
  have hInt2 : (25431383460590469848806464288075360025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-9593901345640688228375688531289357291068399 : Int) * 33865907655284031937754529576887599373628401 + (12775796390662776636040228622068915183727140 : Int) * 25431383460590469848806464288075360025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G000082P08LogArgument.num = (33865907655284031937754529576887599373628401 : Int) ∧ q11EdgeS003G000082P08LogArgument.den = (25431383460590469848806464288075360025000000 : Nat) := N3.canonical hInt2 (-9593901345640688228375688531289357291068399) (12775796390662776636040228622068915183727140) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 144 ≤ 33865907655284031937754529576887599373628401 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (33865907655284031937754529576887599373628401 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 33865907655284031937754529576887599373628401 = 144 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25431383460590469848806464288075360025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25431383460590469848806464288075360025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25431383460590469848806464288075360025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt13 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (25431383460590469848806464288075360025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25431383460590469848806464288075360025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (33865907655284031937754529576887599373628401 : Int) * 1 * (25431383460590469848806464288075360025000000 : Int) = (33865907655284031937754529576887599373628401 : Int) * 25431383460590469848806464288075360025000000 * (1 : Int) := rfl
  have hBridge22 : (q11EdgeS003G000082P08LogArgument / pow2z (0 : Int)) = N3.frac (33865907655284031937754529576887599373628401) (25431383460590469848806464288075360025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (25431383460590469848806464288075360025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25431383460590469848806464288075360024999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (33865907655284031937754529576887599373628401 : Int) * 3 ≤ (4 : Int) * 25431383460590469848806464288075360025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 127810876509783581962268421638641979114797 rfl
  have hBridge42 : (q11EdgeS003G000082P08LogArgument / pow2z (0 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (25431383460590469848806464288075360025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25431383460590469848806464288075360024999999 rfl
  have hInt45 : (2 : Int) * 25431383460590469848806464288075360025000000 ≤ (33865907655284031937754529576887599373628401 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 50734956044671156115650660154512078070885203 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G000082P08LogArgument / pow2z (0 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (144 : Int) - 144 = 0 := rfl
  have he : (Nat.log2 q11EdgeS003G000082P08LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G000082P08LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 33865907655284031937754529576887599373628401 : Int) - (Nat.log2 25431383460590469848806464288075360025000000 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G000082P08LogArgument (0) he hBridge42 hBridge46
theorem q11EdgeS003G000082P08LogDown_exact : rdn (q11EdgeS003G000082P08LogArgument / pow2z q11EdgeS003G000082P08LogK) = q11EdgeS003G000082P08LogDown := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt3 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G000082P08LogK = pow2z (0 : Int) := by simp only [q11EdgeS003G000082P08LogK]
  have hBridge8 : pow2z q11EdgeS003G000082P08LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G000082P08LogArgument = N3.frac (33865907655284031937754529576887599373628401) (25431383460590469848806464288075360025000000) := rfl
  have hInt10 : (25431383460590469848806464288075360025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (25431383460590469848806464288075360025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (33865907655284031937754529576887599373628401 : Int) * 1 * (25431383460590469848806464288075360025000000 : Int) = (33865907655284031937754529576887599373628401 : Int) * 25431383460590469848806464288075360025000000 * (1 : Int) := rfl
  have hBridge15 : (q11EdgeS003G000082P08LogArgument / pow2z q11EdgeS003G000082P08LogK) = N3.frac (33865907655284031937754529576887599373628401) (25431383460590469848806464288075360025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (25431383460590469848806464288075360025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1464173559801 : Int) * 25431383460590469848806464288075360025000000 ≤ (33865907655284031937754529576887599373628401 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16022811558735257629141892328178835829066176 rfl
  have hInt18 : (33865907655284031937754529576887599373628401 : Int) * 1099511627776 < ((1464173559801 : Int)+1) * 25431383460590469848806464288075360025000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9408571901855212219664571959896524195933823 rfl
  have hBridge19 : (rdn (q11EdgeS003G000082P08LogArgument / pow2z q11EdgeS003G000082P08LogK)) = N3.frac (1464173559801) 1099511627776 := root129_rdn_cert (1464173559801 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G000082P08LogDown = N3.frac (1464173559801) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1464173559801 : Int) * 1099511627776 = (1464173559801 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G000082P08LogArgument / pow2z q11EdgeS003G000082P08LogK)) = q11EdgeS003G000082P08LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G000082P08LogUp_exact : rup (q11EdgeS003G000082P08LogArgument / pow2z q11EdgeS003G000082P08LogK) = q11EdgeS003G000082P08LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt3 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G000082P08LogK = pow2z (0 : Int) := by simp only [q11EdgeS003G000082P08LogK]
  have hBridge8 : pow2z q11EdgeS003G000082P08LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G000082P08LogArgument = N3.frac (33865907655284031937754529576887599373628401) (25431383460590469848806464288075360025000000) := rfl
  have hInt10 : (25431383460590469848806464288075360025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (25431383460590469848806464288075360025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (33865907655284031937754529576887599373628401 : Int) * 1 * (25431383460590469848806464288075360025000000 : Int) = (33865907655284031937754529576887599373628401 : Int) * 25431383460590469848806464288075360025000000 * (1 : Int) := rfl
  have hBridge15 : (q11EdgeS003G000082P08LogArgument / pow2z q11EdgeS003G000082P08LogK) = N3.frac (33865907655284031937754529576887599373628401) (25431383460590469848806464288075360025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (25431383460590469848806464288075360025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1464173559802 : Int)-1) * 25431383460590469848806464288075360025000000 < (33865907655284031937754529576887599373628401 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16022811558735257629141892328178835829066175 rfl
  have hInt18 : (33865907655284031937754529576887599373628401 : Int) * 1099511627776 ≤ (1464173559802 : Int) * 25431383460590469848806464288075360025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9408571901855212219664571959896524195933824 rfl
  have hBridge19 : (rup (q11EdgeS003G000082P08LogArgument / pow2z q11EdgeS003G000082P08LogK)) = N3.frac (1464173559802) 1099511627776 := root129_rup_cert (1464173559802 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G000082P08LogUp = N3.frac (732086779901) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1464173559802 : Int) * 549755813888 = (732086779901 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G000082P08LogArgument / pow2z q11EdgeS003G000082P08LogK)) = q11EdgeS003G000082P08LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G000082P08LogY_exact : logCoordinate q11EdgeS003G000082P08LogDown = q11EdgeS003G000082P08LogY := by
  have hBridge1 : q11EdgeS003G000082P08LogDown = N3.frac (1464173559801) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1464173559801 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (364661932025 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS003G000082P08LogDown - (1 : Rat)) = N3.frac (364661932025) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1464173559801 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2563685187577 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS003G000082P08LogDown + (1 : Rat)) = N3.frac (2563685187577) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2563685187577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2563685187577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (364661932025 : Int) * 1099511627776 * (2563685187577 : Int) = (364661932025 : Int) * 1099511627776 * (2563685187577 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G000082P08LogDown - (1 : Rat)) / (q11EdgeS003G000082P08LogDown + (1 : Rat))) = N3.frac (364661932025) (2563685187577) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G000082P08LogDown = ((q11EdgeS003G000082P08LogDown - (1 : Rat)) / (q11EdgeS003G000082P08LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G000082P08LogDown = N3.frac (364661932025) (2563685187577) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G000082P08LogY = N3.frac (364661932025) (2563685187577) := rfl
  have hInt23 : (2563685187577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2563685187577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (364661932025 : Int) * 2563685187577 = (364661932025 : Int) * 2563685187577 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G000082P08LogDown = q11EdgeS003G000082P08LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G000082P08LogH0 : Rat := ((8557268242999567175691520422659261206595764239338495608811523091782666851109517544198654382021601072332752473858252310663219132 : Rat) / 8499241624463288487070941418682142324711117544199595912485668019059311843522633779693528839261167528934847526732737076695174757)
def q11EdgeS003G000082P08LogH1 : Rat := ((436361479820571746375136864874550966863126333162020066911072840737224973456259648354486151010681698311 : Rat) / 1293155608397005855727941613919059992549445327589246312706963643902985850724660487959781054583531042933)
def q11EdgeS003G000082P08LogH2 : Rat := ((199641947969758945755222294225253756891648500692171659887306300844842105523552 : Rat) / 983765082472419985354032933647966675722942063752918462484281300010959696383385)
def q11EdgeS003G000082P08LogH3 : Rat := ((4344965967172654558372583426531790011910082578268559 : Rat) / 29935878751410072111503912927330844954486403635307413)
def q11EdgeS003G000082P08LogH4 : Rat := ((73494104073032745911845844 : Rat) / 650675692359170049837961971)
def q11EdgeS003G000082P08LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G000082P08LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G000082P08LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G000082P08LogP1 : Rat := ((132978324668205720600625 : Rat) / 6572481741001717675130929)
def q11EdgeS003G000082P08LogP2 : Rat := ((17683234831562730071865656748400521510750390625 : Rat) / 43197516235800969857870004224142633411957292403041)
def q11EdgeS003G000082P08LogP3 : Rat := ((2351486942615672818995540281105598691477674336632328240253828369140625 : Rat) / 283914886716427124200298104948908131521772601371693639966603549786712755089)
def q11EdgeS003G000082P08LogP4 : Rat := ((312696794108193374575848494265794538243659567712126271710528846606908150272992773590087890625 : Rat) / 1866025408942288392103811852697056266305115912827195256431404969556978139573824657950622012386047681)
def q11EdgeS003G000082P08LogP5 : Rat := ((41581895809626416255571167364307151550405865608487987499002855151785134119117727516428891297285760955905914306640625 : Rat) / 12264417928518453805297173764332095706653849270129287031003849955352542342745503289601051716105580849833834814910154511825649)
def q11EdgeS003G000082P08LogP6 : Rat := ((5529490841292004553203738074559564597796768429461023372855828178519452343618376468725969490065510468640675166905952278480589389801025390625 : Rat) / 80607662899201647102538779555079942553466319331574079329942455886447986725278547429731275977256937250442779958731331011766441586107380741724895397921)
theorem q11EdgeS003G000082P08LogH6_exact : hsum (q11EdgeS003G000082P08LogY ^ 2) 6 0 = q11EdgeS003G000082P08LogH6 := by
  have hBridge1 : q11EdgeS003G000082P08LogY = N3.frac (364661932025) (2563685187577) := rfl
  have hInt2 : (2563685187577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2563685187577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6572481741001717675130929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (364661932025 : Int) * (364661932025 : Int) * (6572481741001717675130929 : Int) = (132978324668205720600625 : Int) * 2563685187577 * 2563685187577 := rfl
  have hBridge6 : (q11EdgeS003G000082P08LogY * q11EdgeS003G000082P08LogY) = N3.frac (132978324668205720600625) (6572481741001717675130929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G000082P08LogY ^ 2) = (q11EdgeS003G000082P08LogY * q11EdgeS003G000082P08LogY) := pow_two q11EdgeS003G000082P08LogY
  have hBridge8 : (q11EdgeS003G000082P08LogY ^ 2) = N3.frac (132978324668205720600625) (6572481741001717675130929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G000082P08LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G000082P08LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G000082P08LogH5_exact : hsum (q11EdgeS003G000082P08LogY ^ 2) 5 1 = q11EdgeS003G000082P08LogH5 := by
  have hBridge1 : q11EdgeS003G000082P08LogY = N3.frac (364661932025) (2563685187577) := rfl
  have hInt2 : (2563685187577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2563685187577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6572481741001717675130929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (364661932025 : Int) * (364661932025 : Int) * (6572481741001717675130929 : Int) = (132978324668205720600625 : Int) * 2563685187577 * 2563685187577 := rfl
  have hBridge6 : (q11EdgeS003G000082P08LogY * q11EdgeS003G000082P08LogY) = N3.frac (132978324668205720600625) (6572481741001717675130929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G000082P08LogY ^ 2) = (q11EdgeS003G000082P08LogY * q11EdgeS003G000082P08LogY) := pow_two q11EdgeS003G000082P08LogY
  have hBridge8 : (q11EdgeS003G000082P08LogY ^ 2) = N3.frac (132978324668205720600625) (6572481741001717675130929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G000082P08LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G000082P08LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (6572481741001717675130929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (132978324668205720600625 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 6572481741001717675130929 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G000082P08LogY ^ 2) * q11EdgeS003G000082P08LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G000082P08LogY ^ 2) * q11EdgeS003G000082P08LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G000082P08LogY ^ 2) * q11EdgeS003G000082P08LogH6)) = q11EdgeS003G000082P08LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G000082P08LogY ^ 2) 5 0 q11EdgeS003G000082P08LogH6 q11EdgeS003G000082P08LogH5 q11EdgeS003G000082P08LogH6_exact hBridge32
theorem q11EdgeS003G000082P08LogH4_exact : hsum (q11EdgeS003G000082P08LogY ^ 2) 4 2 = q11EdgeS003G000082P08LogH4 := by
  have hBridge1 : q11EdgeS003G000082P08LogY = N3.frac (364661932025) (2563685187577) := rfl
  have hInt2 : (2563685187577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2563685187577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6572481741001717675130929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (364661932025 : Int) * (364661932025 : Int) * (6572481741001717675130929 : Int) = (132978324668205720600625 : Int) * 2563685187577 * 2563685187577 := rfl
  have hBridge6 : (q11EdgeS003G000082P08LogY * q11EdgeS003G000082P08LogY) = N3.frac (132978324668205720600625) (6572481741001717675130929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G000082P08LogY ^ 2) = (q11EdgeS003G000082P08LogY * q11EdgeS003G000082P08LogY) := pow_two q11EdgeS003G000082P08LogY
  have hBridge8 : (q11EdgeS003G000082P08LogY ^ 2) = N3.frac (132978324668205720600625) (6572481741001717675130929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G000082P08LogH4 = N3.frac (73494104073032745911845844) (650675692359170049837961971) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G000082P08LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (6572481741001717675130929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (72297299151018894426440219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (132978324668205720600625 : Int) * (1 : Int) * (72297299151018894426440219 : Int) = (132978324668205720600625 : Int) * 6572481741001717675130929 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G000082P08LogY ^ 2) * q11EdgeS003G000082P08LogH5) = N3.frac (132978324668205720600625) (72297299151018894426440219) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (72297299151018894426440219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (650675692359170049837961971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 72297299151018894426440219 + (132978324668205720600625 : Int) * 9) * (650675692359170049837961971 : Int) = (73494104073032745911845844 : Int) * 9 * 72297299151018894426440219 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G000082P08LogY ^ 2) * q11EdgeS003G000082P08LogH5)) = N3.frac (73494104073032745911845844) (650675692359170049837961971) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (650675692359170049837961971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (650675692359170049837961971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (73494104073032745911845844 : Int) * 650675692359170049837961971 = (73494104073032745911845844 : Int) * 650675692359170049837961971 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G000082P08LogY ^ 2) * q11EdgeS003G000082P08LogH5)) = q11EdgeS003G000082P08LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G000082P08LogY ^ 2) 4 1 q11EdgeS003G000082P08LogH5 q11EdgeS003G000082P08LogH4 q11EdgeS003G000082P08LogH5_exact hBridge32
theorem q11EdgeS003G000082P08LogH3_exact : hsum (q11EdgeS003G000082P08LogY ^ 2) 3 3 = q11EdgeS003G000082P08LogH3 := by
  have hBridge1 : q11EdgeS003G000082P08LogY = N3.frac (364661932025) (2563685187577) := rfl
  have hInt2 : (2563685187577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2563685187577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6572481741001717675130929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (364661932025 : Int) * (364661932025 : Int) * (6572481741001717675130929 : Int) = (132978324668205720600625 : Int) * 2563685187577 * 2563685187577 := rfl
  have hBridge6 : (q11EdgeS003G000082P08LogY * q11EdgeS003G000082P08LogY) = N3.frac (132978324668205720600625) (6572481741001717675130929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G000082P08LogY ^ 2) = (q11EdgeS003G000082P08LogY * q11EdgeS003G000082P08LogY) := pow_two q11EdgeS003G000082P08LogY
  have hBridge8 : (q11EdgeS003G000082P08LogY ^ 2) = N3.frac (132978324668205720600625) (6572481741001717675130929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G000082P08LogH3 = N3.frac (4344965967172654558372583426531790011910082578268559) (29935878751410072111503912927330844954486403635307413) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G000082P08LogH4 = N3.frac (73494104073032745911845844) (650675692359170049837961971) := rfl
  have hInt19 : (6572481741001717675130929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (650675692359170049837961971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4276554107344296015929130418190120707783771947901059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (132978324668205720600625 : Int) * (73494104073032745911845844 : Int) * (4276554107344296015929130418190120707783771947901059 : Int) = (9773122832622648920493286905952757732330090052500 : Int) * 6572481741001717675130929 * 650675692359170049837961971 := rfl
  have hBridge23 : ((q11EdgeS003G000082P08LogY ^ 2) * q11EdgeS003G000082P08LogH4) = N3.frac (9773122832622648920493286905952757732330090052500) (4276554107344296015929130418190120707783771947901059) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4276554107344296015929130418190120707783771947901059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (29935878751410072111503912927330844954486403635307413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4276554107344296015929130418190120707783771947901059 + (9773122832622648920493286905952757732330090052500 : Int) * 7) * (29935878751410072111503912927330844954486403635307413 : Int) = (4344965967172654558372583426531790011910082578268559 : Int) * 7 * 4276554107344296015929130418190120707783771947901059 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G000082P08LogY ^ 2) * q11EdgeS003G000082P08LogH4)) = N3.frac (4344965967172654558372583426531790011910082578268559) (29935878751410072111503912927330844954486403635307413) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (29935878751410072111503912927330844954486403635307413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (29935878751410072111503912927330844954486403635307413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4344965967172654558372583426531790011910082578268559 : Int) * 29935878751410072111503912927330844954486403635307413 = (4344965967172654558372583426531790011910082578268559 : Int) * 29935878751410072111503912927330844954486403635307413 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G000082P08LogY ^ 2) * q11EdgeS003G000082P08LogH4)) = q11EdgeS003G000082P08LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G000082P08LogY ^ 2) 3 2 q11EdgeS003G000082P08LogH4 q11EdgeS003G000082P08LogH3 q11EdgeS003G000082P08LogH4_exact hBridge32
theorem q11EdgeS003G000082P08LogH2_exact : hsum (q11EdgeS003G000082P08LogY ^ 2) 2 4 = q11EdgeS003G000082P08LogH2 := by
  have hBridge1 : q11EdgeS003G000082P08LogY = N3.frac (364661932025) (2563685187577) := rfl
  have hInt2 : (2563685187577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2563685187577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6572481741001717675130929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (364661932025 : Int) * (364661932025 : Int) * (6572481741001717675130929 : Int) = (132978324668205720600625 : Int) * 2563685187577 * 2563685187577 := rfl
  have hBridge6 : (q11EdgeS003G000082P08LogY * q11EdgeS003G000082P08LogY) = N3.frac (132978324668205720600625) (6572481741001717675130929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G000082P08LogY ^ 2) = (q11EdgeS003G000082P08LogY * q11EdgeS003G000082P08LogY) := pow_two q11EdgeS003G000082P08LogY
  have hBridge8 : (q11EdgeS003G000082P08LogY ^ 2) = N3.frac (132978324668205720600625) (6572481741001717675130929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G000082P08LogH2 = N3.frac (199641947969758945755222294225253756891648500692171659887306300844842105523552) (983765082472419985354032933647966675722942063752918462484281300010959696383385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G000082P08LogH3 = N3.frac (4344965967172654558372583426531790011910082578268559) (29935878751410072111503912927330844954486403635307413) := rfl
  have hInt19 : (6572481741001717675130929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (29935878751410072111503912927330844954486403635307413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (196753016494483997070806586729593335144588412750583692496856260002191939276677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (132978324668205720600625 : Int) * (4344965967172654558372583426531790011910082578268559 : Int) * (196753016494483997070806586729593335144588412750583692496856260002191939276677 : Int) = (577786295054989736883141499132084349412017588317593478090008168530033249375 : Int) * 6572481741001717675130929 * 29935878751410072111503912927330844954486403635307413 := rfl
  have hBridge23 : ((q11EdgeS003G000082P08LogY ^ 2) * q11EdgeS003G000082P08LogH3) = N3.frac (577786295054989736883141499132084349412017588317593478090008168530033249375) (196753016494483997070806586729593335144588412750583692496856260002191939276677) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (196753016494483997070806586729593335144588412750583692496856260002191939276677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (983765082472419985354032933647966675722942063752918462484281300010959696383385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 196753016494483997070806586729593335144588412750583692496856260002191939276677 + (577786295054989736883141499132084349412017588317593478090008168530033249375 : Int) * 5) * (983765082472419985354032933647966675722942063752918462484281300010959696383385 : Int) = (199641947969758945755222294225253756891648500692171659887306300844842105523552 : Int) * 5 * 196753016494483997070806586729593335144588412750583692496856260002191939276677 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G000082P08LogY ^ 2) * q11EdgeS003G000082P08LogH3)) = N3.frac (199641947969758945755222294225253756891648500692171659887306300844842105523552) (983765082472419985354032933647966675722942063752918462484281300010959696383385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (983765082472419985354032933647966675722942063752918462484281300010959696383385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (983765082472419985354032933647966675722942063752918462484281300010959696383385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (199641947969758945755222294225253756891648500692171659887306300844842105523552 : Int) * 983765082472419985354032933647966675722942063752918462484281300010959696383385 = (199641947969758945755222294225253756891648500692171659887306300844842105523552 : Int) * 983765082472419985354032933647966675722942063752918462484281300010959696383385 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G000082P08LogY ^ 2) * q11EdgeS003G000082P08LogH3)) = q11EdgeS003G000082P08LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G000082P08LogY ^ 2) 2 3 q11EdgeS003G000082P08LogH3 q11EdgeS003G000082P08LogH2 q11EdgeS003G000082P08LogH3_exact hBridge32
theorem q11EdgeS003G000082P08LogH1_exact : hsum (q11EdgeS003G000082P08LogY ^ 2) 1 5 = q11EdgeS003G000082P08LogH1 := by
  have hBridge1 : q11EdgeS003G000082P08LogY = N3.frac (364661932025) (2563685187577) := rfl
  have hInt2 : (2563685187577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2563685187577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6572481741001717675130929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (364661932025 : Int) * (364661932025 : Int) * (6572481741001717675130929 : Int) = (132978324668205720600625 : Int) * 2563685187577 * 2563685187577 := rfl
  have hBridge6 : (q11EdgeS003G000082P08LogY * q11EdgeS003G000082P08LogY) = N3.frac (132978324668205720600625) (6572481741001717675130929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G000082P08LogY ^ 2) = (q11EdgeS003G000082P08LogY * q11EdgeS003G000082P08LogY) := pow_two q11EdgeS003G000082P08LogY
  have hBridge8 : (q11EdgeS003G000082P08LogY ^ 2) = N3.frac (132978324668205720600625) (6572481741001717675130929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G000082P08LogH1 = N3.frac (436361479820571746375136864874550966863126333162020066911072840737224973456259648354486151010681698311) (1293155608397005855727941613919059992549445327589246312706963643902985850724660487959781054583531042933) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G000082P08LogH2 = N3.frac (199641947969758945755222294225253756891648500692171659887306300844842105523552) (983765082472419985354032933647966675722942063752918462484281300010959696383385) := rfl
  have hInt19 : (6572481741001717675130929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (983765082472419985354032933647966675722942063752918462484281300010959696383385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1293155608397005855727941613919059992549445327589246312706963643902985850724660487959781054583531042933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (132978324668205720600625 : Int) * (199641947969758945755222294225253756891648500692171659887306300844842105523552 : Int) * (1293155608397005855727941613919059992549445327589246312706963643902985850724660487959781054583531042933 : Int) = (5309610354903127799156326901530969346644557298937962675418292769563023214706152367892466149504684000 : Int) * 6572481741001717675130929 * 983765082472419985354032933647966675722942063752918462484281300010959696383385 := rfl
  have hBridge23 : ((q11EdgeS003G000082P08LogY ^ 2) * q11EdgeS003G000082P08LogH2) = N3.frac (5309610354903127799156326901530969346644557298937962675418292769563023214706152367892466149504684000) (1293155608397005855727941613919059992549445327589246312706963643902985850724660487959781054583531042933) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1293155608397005855727941613919059992549445327589246312706963643902985850724660487959781054583531042933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1293155608397005855727941613919059992549445327589246312706963643902985850724660487959781054583531042933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1293155608397005855727941613919059992549445327589246312706963643902985850724660487959781054583531042933 + (5309610354903127799156326901530969346644557298937962675418292769563023214706152367892466149504684000 : Int) * 3) * (1293155608397005855727941613919059992549445327589246312706963643902985850724660487959781054583531042933 : Int) = (436361479820571746375136864874550966863126333162020066911072840737224973456259648354486151010681698311 : Int) * 3 * 1293155608397005855727941613919059992549445327589246312706963643902985850724660487959781054583531042933 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G000082P08LogY ^ 2) * q11EdgeS003G000082P08LogH2)) = N3.frac (436361479820571746375136864874550966863126333162020066911072840737224973456259648354486151010681698311) (1293155608397005855727941613919059992549445327589246312706963643902985850724660487959781054583531042933) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1293155608397005855727941613919059992549445327589246312706963643902985850724660487959781054583531042933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1293155608397005855727941613919059992549445327589246312706963643902985850724660487959781054583531042933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (436361479820571746375136864874550966863126333162020066911072840737224973456259648354486151010681698311 : Int) * 1293155608397005855727941613919059992549445327589246312706963643902985850724660487959781054583531042933 = (436361479820571746375136864874550966863126333162020066911072840737224973456259648354486151010681698311 : Int) * 1293155608397005855727941613919059992549445327589246312706963643902985850724660487959781054583531042933 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G000082P08LogY ^ 2) * q11EdgeS003G000082P08LogH2)) = q11EdgeS003G000082P08LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G000082P08LogY ^ 2) 1 4 q11EdgeS003G000082P08LogH2 q11EdgeS003G000082P08LogH1 q11EdgeS003G000082P08LogH2_exact hBridge32
theorem q11EdgeS003G000082P08LogH0_exact : hsum (q11EdgeS003G000082P08LogY ^ 2) 0 6 = q11EdgeS003G000082P08LogH0 := by
  have hBridge1 : q11EdgeS003G000082P08LogY = N3.frac (364661932025) (2563685187577) := rfl
  have hInt2 : (2563685187577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2563685187577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6572481741001717675130929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (364661932025 : Int) * (364661932025 : Int) * (6572481741001717675130929 : Int) = (132978324668205720600625 : Int) * 2563685187577 * 2563685187577 := rfl
  have hBridge6 : (q11EdgeS003G000082P08LogY * q11EdgeS003G000082P08LogY) = N3.frac (132978324668205720600625) (6572481741001717675130929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G000082P08LogY ^ 2) = (q11EdgeS003G000082P08LogY * q11EdgeS003G000082P08LogY) := pow_two q11EdgeS003G000082P08LogY
  have hBridge8 : (q11EdgeS003G000082P08LogY ^ 2) = N3.frac (132978324668205720600625) (6572481741001717675130929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G000082P08LogH0 = N3.frac (8557268242999567175691520422659261206595764239338495608811523091782666851109517544198654382021601072332752473858252310663219132) (8499241624463288487070941418682142324711117544199595912485668019059311843522633779693528839261167528934847526732737076695174757) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G000082P08LogH1 = N3.frac (436361479820571746375136864874550966863126333162020066911072840737224973456259648354486151010681698311) (1293155608397005855727941613919059992549445327589246312706963643902985850724660487959781054583531042933) := rfl
  have hInt19 : (6572481741001717675130929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1293155608397005855727941613919059992549445327589246312706963643902985850724660487959781054583531042933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (8499241624463288487070941418682142324711117544199595912485668019059311843522633779693528839261167528934847526732737076695174757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (132978324668205720600625 : Int) * (436361479820571746375136864874550966863126333162020066911072840737224973456259648354486151010681698311 : Int) * (8499241624463288487070941418682142324711117544199595912485668019059311843522633779693528839261167528934847526732737076695174757 : Int) = (58026618536278688620579003977118881884646695138899696325855072723355007586883764505125542760433543397904947125515233968044375 : Int) * 6572481741001717675130929 * 1293155608397005855727941613919059992549445327589246312706963643902985850724660487959781054583531042933 := rfl
  have hBridge23 : ((q11EdgeS003G000082P08LogY ^ 2) * q11EdgeS003G000082P08LogH1) = N3.frac (58026618536278688620579003977118881884646695138899696325855072723355007586883764505125542760433543397904947125515233968044375) (8499241624463288487070941418682142324711117544199595912485668019059311843522633779693528839261167528934847526732737076695174757) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (8499241624463288487070941418682142324711117544199595912485668019059311843522633779693528839261167528934847526732737076695174757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (8499241624463288487070941418682142324711117544199595912485668019059311843522633779693528839261167528934847526732737076695174757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 8499241624463288487070941418682142324711117544199595912485668019059311843522633779693528839261167528934847526732737076695174757 + (58026618536278688620579003977118881884646695138899696325855072723355007586883764505125542760433543397904947125515233968044375 : Int) * 1) * (8499241624463288487070941418682142324711117544199595912485668019059311843522633779693528839261167528934847526732737076695174757 : Int) = (8557268242999567175691520422659261206595764239338495608811523091782666851109517544198654382021601072332752473858252310663219132 : Int) * 1 * 8499241624463288487070941418682142324711117544199595912485668019059311843522633779693528839261167528934847526732737076695174757 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G000082P08LogY ^ 2) * q11EdgeS003G000082P08LogH1)) = N3.frac (8557268242999567175691520422659261206595764239338495608811523091782666851109517544198654382021601072332752473858252310663219132) (8499241624463288487070941418682142324711117544199595912485668019059311843522633779693528839261167528934847526732737076695174757) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (8499241624463288487070941418682142324711117544199595912485668019059311843522633779693528839261167528934847526732737076695174757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8499241624463288487070941418682142324711117544199595912485668019059311843522633779693528839261167528934847526732737076695174757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8557268242999567175691520422659261206595764239338495608811523091782666851109517544198654382021601072332752473858252310663219132 : Int) * 8499241624463288487070941418682142324711117544199595912485668019059311843522633779693528839261167528934847526732737076695174757 = (8557268242999567175691520422659261206595764239338495608811523091782666851109517544198654382021601072332752473858252310663219132 : Int) * 8499241624463288487070941418682142324711117544199595912485668019059311843522633779693528839261167528934847526732737076695174757 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G000082P08LogY ^ 2) * q11EdgeS003G000082P08LogH1)) = q11EdgeS003G000082P08LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G000082P08LogY ^ 2) 0 5 q11EdgeS003G000082P08LogH1 q11EdgeS003G000082P08LogH0 q11EdgeS003G000082P08LogH1_exact hBridge32
theorem q11EdgeS003G000082P08LogP0_exact : (q11EdgeS003G000082P08LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G000082P08LogP0 := by
  have hBridge1 : q11EdgeS003G000082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G000082P08LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G000082P08LogP1_exact : (q11EdgeS003G000082P08LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G000082P08LogP1 := by
  have hBridge1 : q11EdgeS003G000082P08LogP1 = N3.frac (132978324668205720600625) (6572481741001717675130929) := rfl
  have hBridge2 : q11EdgeS003G000082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G000082P08LogY = N3.frac (364661932025) (2563685187577) := rfl
  have hInt4 : (2563685187577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2563685187577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6572481741001717675130929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (364661932025 : Int) * (364661932025 : Int) * (6572481741001717675130929 : Int) = (132978324668205720600625 : Int) * 2563685187577 * 2563685187577 := rfl
  have hBridge8 : (q11EdgeS003G000082P08LogY * q11EdgeS003G000082P08LogY) = N3.frac (132978324668205720600625) (6572481741001717675130929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G000082P08LogY ^ 2) = (q11EdgeS003G000082P08LogY * q11EdgeS003G000082P08LogY) := pow_two q11EdgeS003G000082P08LogY
  have hBridge10 : (q11EdgeS003G000082P08LogY ^ 2) = N3.frac (132978324668205720600625) (6572481741001717675130929) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6572481741001717675130929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6572481741001717675130929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (132978324668205720600625 : Int) * (6572481741001717675130929 : Int) = (132978324668205720600625 : Int) * 1 * 6572481741001717675130929 := rfl
  have hBridge15 : (q11EdgeS003G000082P08LogP0 * (q11EdgeS003G000082P08LogY ^ 2)) = N3.frac (132978324668205720600625) (6572481741001717675130929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6572481741001717675130929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (6572481741001717675130929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (132978324668205720600625 : Int) * 6572481741001717675130929 = (132978324668205720600625 : Int) * 6572481741001717675130929 := rfl
  have hBridge19 : (q11EdgeS003G000082P08LogP0 * (q11EdgeS003G000082P08LogY ^ 2)) = q11EdgeS003G000082P08LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G000082P08LogY ^ 2) 0 q11EdgeS003G000082P08LogP0 q11EdgeS003G000082P08LogP1 q11EdgeS003G000082P08LogP0_exact hBridge19
theorem q11EdgeS003G000082P08LogP2_exact : (q11EdgeS003G000082P08LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G000082P08LogP2 := by
  have hBridge1 : q11EdgeS003G000082P08LogP2 = N3.frac (17683234831562730071865656748400521510750390625) (43197516235800969857870004224142633411957292403041) := rfl
  have hBridge2 : q11EdgeS003G000082P08LogP1 = N3.frac (132978324668205720600625) (6572481741001717675130929) := rfl
  have hBridge3 : q11EdgeS003G000082P08LogY = N3.frac (364661932025) (2563685187577) := rfl
  have hInt4 : (2563685187577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2563685187577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6572481741001717675130929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (364661932025 : Int) * (364661932025 : Int) * (6572481741001717675130929 : Int) = (132978324668205720600625 : Int) * 2563685187577 * 2563685187577 := rfl
  have hBridge8 : (q11EdgeS003G000082P08LogY * q11EdgeS003G000082P08LogY) = N3.frac (132978324668205720600625) (6572481741001717675130929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G000082P08LogY ^ 2) = (q11EdgeS003G000082P08LogY * q11EdgeS003G000082P08LogY) := pow_two q11EdgeS003G000082P08LogY
  have hBridge10 : (q11EdgeS003G000082P08LogY ^ 2) = N3.frac (132978324668205720600625) (6572481741001717675130929) := hBridge9.trans hBridge8
  have hInt11 : (6572481741001717675130929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6572481741001717675130929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (43197516235800969857870004224142633411957292403041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (132978324668205720600625 : Int) * (132978324668205720600625 : Int) * (43197516235800969857870004224142633411957292403041 : Int) = (17683234831562730071865656748400521510750390625 : Int) * 6572481741001717675130929 * 6572481741001717675130929 := rfl
  have hBridge15 : (q11EdgeS003G000082P08LogP1 * (q11EdgeS003G000082P08LogY ^ 2)) = N3.frac (17683234831562730071865656748400521510750390625) (43197516235800969857870004224142633411957292403041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (43197516235800969857870004224142633411957292403041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (43197516235800969857870004224142633411957292403041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (17683234831562730071865656748400521510750390625 : Int) * 43197516235800969857870004224142633411957292403041 = (17683234831562730071865656748400521510750390625 : Int) * 43197516235800969857870004224142633411957292403041 := rfl
  have hBridge19 : (q11EdgeS003G000082P08LogP1 * (q11EdgeS003G000082P08LogY ^ 2)) = q11EdgeS003G000082P08LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G000082P08LogY ^ 2) 1 q11EdgeS003G000082P08LogP1 q11EdgeS003G000082P08LogP2 q11EdgeS003G000082P08LogP1_exact hBridge19
theorem q11EdgeS003G000082P08LogP3_exact : (q11EdgeS003G000082P08LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G000082P08LogP3 := by
  have hBridge1 : q11EdgeS003G000082P08LogP3 = N3.frac (2351486942615672818995540281105598691477674336632328240253828369140625) (283914886716427124200298104948908131521772601371693639966603549786712755089) := rfl
  have hBridge2 : q11EdgeS003G000082P08LogP2 = N3.frac (17683234831562730071865656748400521510750390625) (43197516235800969857870004224142633411957292403041) := rfl
  have hBridge3 : q11EdgeS003G000082P08LogY = N3.frac (364661932025) (2563685187577) := rfl
  have hInt4 : (2563685187577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2563685187577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6572481741001717675130929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (364661932025 : Int) * (364661932025 : Int) * (6572481741001717675130929 : Int) = (132978324668205720600625 : Int) * 2563685187577 * 2563685187577 := rfl
  have hBridge8 : (q11EdgeS003G000082P08LogY * q11EdgeS003G000082P08LogY) = N3.frac (132978324668205720600625) (6572481741001717675130929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G000082P08LogY ^ 2) = (q11EdgeS003G000082P08LogY * q11EdgeS003G000082P08LogY) := pow_two q11EdgeS003G000082P08LogY
  have hBridge10 : (q11EdgeS003G000082P08LogY ^ 2) = N3.frac (132978324668205720600625) (6572481741001717675130929) := hBridge9.trans hBridge8
  have hInt11 : (43197516235800969857870004224142633411957292403041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6572481741001717675130929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (283914886716427124200298104948908131521772601371693639966603549786712755089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (17683234831562730071865656748400521510750390625 : Int) * (132978324668205720600625 : Int) * (283914886716427124200298104948908131521772601371693639966603549786712755089 : Int) = (2351486942615672818995540281105598691477674336632328240253828369140625 : Int) * 43197516235800969857870004224142633411957292403041 * 6572481741001717675130929 := rfl
  have hBridge15 : (q11EdgeS003G000082P08LogP2 * (q11EdgeS003G000082P08LogY ^ 2)) = N3.frac (2351486942615672818995540281105598691477674336632328240253828369140625) (283914886716427124200298104948908131521772601371693639966603549786712755089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (283914886716427124200298104948908131521772601371693639966603549786712755089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (283914886716427124200298104948908131521772601371693639966603549786712755089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2351486942615672818995540281105598691477674336632328240253828369140625 : Int) * 283914886716427124200298104948908131521772601371693639966603549786712755089 = (2351486942615672818995540281105598691477674336632328240253828369140625 : Int) * 283914886716427124200298104948908131521772601371693639966603549786712755089 := rfl
  have hBridge19 : (q11EdgeS003G000082P08LogP2 * (q11EdgeS003G000082P08LogY ^ 2)) = q11EdgeS003G000082P08LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G000082P08LogY ^ 2) 2 q11EdgeS003G000082P08LogP2 q11EdgeS003G000082P08LogP3 q11EdgeS003G000082P08LogP2_exact hBridge19
theorem q11EdgeS003G000082P08LogP4_exact : (q11EdgeS003G000082P08LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G000082P08LogP4 := by
  have hBridge1 : q11EdgeS003G000082P08LogP4 = N3.frac (312696794108193374575848494265794538243659567712126271710528846606908150272992773590087890625) (1866025408942288392103811852697056266305115912827195256431404969556978139573824657950622012386047681) := rfl
  have hBridge2 : q11EdgeS003G000082P08LogP3 = N3.frac (2351486942615672818995540281105598691477674336632328240253828369140625) (283914886716427124200298104948908131521772601371693639966603549786712755089) := rfl
  have hBridge3 : q11EdgeS003G000082P08LogY = N3.frac (364661932025) (2563685187577) := rfl
  have hInt4 : (2563685187577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2563685187577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6572481741001717675130929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (364661932025 : Int) * (364661932025 : Int) * (6572481741001717675130929 : Int) = (132978324668205720600625 : Int) * 2563685187577 * 2563685187577 := rfl
  have hBridge8 : (q11EdgeS003G000082P08LogY * q11EdgeS003G000082P08LogY) = N3.frac (132978324668205720600625) (6572481741001717675130929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G000082P08LogY ^ 2) = (q11EdgeS003G000082P08LogY * q11EdgeS003G000082P08LogY) := pow_two q11EdgeS003G000082P08LogY
  have hBridge10 : (q11EdgeS003G000082P08LogY ^ 2) = N3.frac (132978324668205720600625) (6572481741001717675130929) := hBridge9.trans hBridge8
  have hInt11 : (283914886716427124200298104948908131521772601371693639966603549786712755089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6572481741001717675130929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1866025408942288392103811852697056266305115912827195256431404969556978139573824657950622012386047681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2351486942615672818995540281105598691477674336632328240253828369140625 : Int) * (132978324668205720600625 : Int) * (1866025408942288392103811852697056266305115912827195256431404969556978139573824657950622012386047681 : Int) = (312696794108193374575848494265794538243659567712126271710528846606908150272992773590087890625 : Int) * 283914886716427124200298104948908131521772601371693639966603549786712755089 * 6572481741001717675130929 := rfl
  have hBridge15 : (q11EdgeS003G000082P08LogP3 * (q11EdgeS003G000082P08LogY ^ 2)) = N3.frac (312696794108193374575848494265794538243659567712126271710528846606908150272992773590087890625) (1866025408942288392103811852697056266305115912827195256431404969556978139573824657950622012386047681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1866025408942288392103811852697056266305115912827195256431404969556978139573824657950622012386047681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1866025408942288392103811852697056266305115912827195256431404969556978139573824657950622012386047681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (312696794108193374575848494265794538243659567712126271710528846606908150272992773590087890625 : Int) * 1866025408942288392103811852697056266305115912827195256431404969556978139573824657950622012386047681 = (312696794108193374575848494265794538243659567712126271710528846606908150272992773590087890625 : Int) * 1866025408942288392103811852697056266305115912827195256431404969556978139573824657950622012386047681 := rfl
  have hBridge19 : (q11EdgeS003G000082P08LogP3 * (q11EdgeS003G000082P08LogY ^ 2)) = q11EdgeS003G000082P08LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G000082P08LogY ^ 2) 3 q11EdgeS003G000082P08LogP3 q11EdgeS003G000082P08LogP4 q11EdgeS003G000082P08LogP3_exact hBridge19
theorem q11EdgeS003G000082P08LogP5_exact : (q11EdgeS003G000082P08LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G000082P08LogP5 := by
  have hBridge1 : q11EdgeS003G000082P08LogP5 = N3.frac (41581895809626416255571167364307151550405865608487987499002855151785134119117727516428891297285760955905914306640625) (12264417928518453805297173764332095706653849270129287031003849955352542342745503289601051716105580849833834814910154511825649) := rfl
  have hBridge2 : q11EdgeS003G000082P08LogP4 = N3.frac (312696794108193374575848494265794538243659567712126271710528846606908150272992773590087890625) (1866025408942288392103811852697056266305115912827195256431404969556978139573824657950622012386047681) := rfl
  have hBridge3 : q11EdgeS003G000082P08LogY = N3.frac (364661932025) (2563685187577) := rfl
  have hInt4 : (2563685187577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2563685187577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6572481741001717675130929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (364661932025 : Int) * (364661932025 : Int) * (6572481741001717675130929 : Int) = (132978324668205720600625 : Int) * 2563685187577 * 2563685187577 := rfl
  have hBridge8 : (q11EdgeS003G000082P08LogY * q11EdgeS003G000082P08LogY) = N3.frac (132978324668205720600625) (6572481741001717675130929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G000082P08LogY ^ 2) = (q11EdgeS003G000082P08LogY * q11EdgeS003G000082P08LogY) := pow_two q11EdgeS003G000082P08LogY
  have hBridge10 : (q11EdgeS003G000082P08LogY ^ 2) = N3.frac (132978324668205720600625) (6572481741001717675130929) := hBridge9.trans hBridge8
  have hInt11 : (1866025408942288392103811852697056266305115912827195256431404969556978139573824657950622012386047681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6572481741001717675130929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (12264417928518453805297173764332095706653849270129287031003849955352542342745503289601051716105580849833834814910154511825649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (312696794108193374575848494265794538243659567712126271710528846606908150272992773590087890625 : Int) * (132978324668205720600625 : Int) * (12264417928518453805297173764332095706653849270129287031003849955352542342745503289601051716105580849833834814910154511825649 : Int) = (41581895809626416255571167364307151550405865608487987499002855151785134119117727516428891297285760955905914306640625 : Int) * 1866025408942288392103811852697056266305115912827195256431404969556978139573824657950622012386047681 * 6572481741001717675130929 := rfl
  have hBridge15 : (q11EdgeS003G000082P08LogP4 * (q11EdgeS003G000082P08LogY ^ 2)) = N3.frac (41581895809626416255571167364307151550405865608487987499002855151785134119117727516428891297285760955905914306640625) (12264417928518453805297173764332095706653849270129287031003849955352542342745503289601051716105580849833834814910154511825649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (12264417928518453805297173764332095706653849270129287031003849955352542342745503289601051716105580849833834814910154511825649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (12264417928518453805297173764332095706653849270129287031003849955352542342745503289601051716105580849833834814910154511825649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (41581895809626416255571167364307151550405865608487987499002855151785134119117727516428891297285760955905914306640625 : Int) * 12264417928518453805297173764332095706653849270129287031003849955352542342745503289601051716105580849833834814910154511825649 = (41581895809626416255571167364307151550405865608487987499002855151785134119117727516428891297285760955905914306640625 : Int) * 12264417928518453805297173764332095706653849270129287031003849955352542342745503289601051716105580849833834814910154511825649 := rfl
  have hBridge19 : (q11EdgeS003G000082P08LogP4 * (q11EdgeS003G000082P08LogY ^ 2)) = q11EdgeS003G000082P08LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G000082P08LogY ^ 2) 4 q11EdgeS003G000082P08LogP4 q11EdgeS003G000082P08LogP5 q11EdgeS003G000082P08LogP4_exact hBridge19
theorem q11EdgeS003G000082P08LogP6_exact : (q11EdgeS003G000082P08LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G000082P08LogP6 := by
  have hBridge1 : q11EdgeS003G000082P08LogP6 = N3.frac (5529490841292004553203738074559564597796768429461023372855828178519452343618376468725969490065510468640675166905952278480589389801025390625) (80607662899201647102538779555079942553466319331574079329942455886447986725278547429731275977256937250442779958731331011766441586107380741724895397921) := rfl
  have hBridge2 : q11EdgeS003G000082P08LogP5 = N3.frac (41581895809626416255571167364307151550405865608487987499002855151785134119117727516428891297285760955905914306640625) (12264417928518453805297173764332095706653849270129287031003849955352542342745503289601051716105580849833834814910154511825649) := rfl
  have hBridge3 : q11EdgeS003G000082P08LogY = N3.frac (364661932025) (2563685187577) := rfl
  have hInt4 : (2563685187577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2563685187577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6572481741001717675130929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (364661932025 : Int) * (364661932025 : Int) * (6572481741001717675130929 : Int) = (132978324668205720600625 : Int) * 2563685187577 * 2563685187577 := rfl
  have hBridge8 : (q11EdgeS003G000082P08LogY * q11EdgeS003G000082P08LogY) = N3.frac (132978324668205720600625) (6572481741001717675130929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G000082P08LogY ^ 2) = (q11EdgeS003G000082P08LogY * q11EdgeS003G000082P08LogY) := pow_two q11EdgeS003G000082P08LogY
  have hBridge10 : (q11EdgeS003G000082P08LogY ^ 2) = N3.frac (132978324668205720600625) (6572481741001717675130929) := hBridge9.trans hBridge8
  have hInt11 : (12264417928518453805297173764332095706653849270129287031003849955352542342745503289601051716105580849833834814910154511825649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6572481741001717675130929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (80607662899201647102538779555079942553466319331574079329942455886447986725278547429731275977256937250442779958731331011766441586107380741724895397921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (41581895809626416255571167364307151550405865608487987499002855151785134119117727516428891297285760955905914306640625 : Int) * (132978324668205720600625 : Int) * (80607662899201647102538779555079942553466319331574079329942455886447986725278547429731275977256937250442779958731331011766441586107380741724895397921 : Int) = (5529490841292004553203738074559564597796768429461023372855828178519452343618376468725969490065510468640675166905952278480589389801025390625 : Int) * 12264417928518453805297173764332095706653849270129287031003849955352542342745503289601051716105580849833834814910154511825649 * 6572481741001717675130929 := rfl
  have hBridge15 : (q11EdgeS003G000082P08LogP5 * (q11EdgeS003G000082P08LogY ^ 2)) = N3.frac (5529490841292004553203738074559564597796768429461023372855828178519452343618376468725969490065510468640675166905952278480589389801025390625) (80607662899201647102538779555079942553466319331574079329942455886447986725278547429731275977256937250442779958731331011766441586107380741724895397921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (80607662899201647102538779555079942553466319331574079329942455886447986725278547429731275977256937250442779958731331011766441586107380741724895397921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (80607662899201647102538779555079942553466319331574079329942455886447986725278547429731275977256937250442779958731331011766441586107380741724895397921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5529490841292004553203738074559564597796768429461023372855828178519452343618376468725969490065510468640675166905952278480589389801025390625 : Int) * 80607662899201647102538779555079942553466319331574079329942455886447986725278547429731275977256937250442779958731331011766441586107380741724895397921 = (5529490841292004553203738074559564597796768429461023372855828178519452343618376468725969490065510468640675166905952278480589389801025390625 : Int) * 80607662899201647102538779555079942553466319331574079329942455886447986725278547429731275977256937250442779958731331011766441586107380741724895397921 := rfl
  have hBridge19 : (q11EdgeS003G000082P08LogP5 * (q11EdgeS003G000082P08LogY ^ 2)) = q11EdgeS003G000082P08LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G000082P08LogY ^ 2) 5 q11EdgeS003G000082P08LogP5 q11EdgeS003G000082P08LogP6 q11EdgeS003G000082P08LogP5_exact hBridge19
def q11EdgeS003G000082P08LogPositive : QI := ⟨((314927457235 : Rat) / 1099511627776), ((307546345 : Rat) / 1073741824)⟩
theorem q11EdgeS003G000082P08LogPositive_exact : logPos q11EdgeS003G000082P08LogArgument q11EdgeS003G000082P08LogK = q11EdgeS003G000082P08LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G000082P08LogArgument q11EdgeS003G000082P08LogK q11EdgeS003G000082P08LogDown q11EdgeS003G000082P08LogUp q11EdgeS003G000082P08LogY q11EdgeS003G000082P08LogH0 q11EdgeS003G000082P08LogP6 q11EdgeS003G000082P08LogPositive
    q11EdgeS003G000082P08LogDown_exact q11EdgeS003G000082P08LogUp_exact q11EdgeS003G000082P08LogY_exact q11EdgeS003G000082P08LogH0_exact q11EdgeS003G000082P08LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G000082P08LogDown = N3.frac (1464173559801) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G000082P08LogUp = N3.frac (732086779901) (549755813888) := rfl
  have hBridge6 : q11EdgeS003G000082P08LogY = N3.frac (364661932025) (2563685187577) := rfl
  have hBridge7 : q11EdgeS003G000082P08LogH0 = N3.frac (8557268242999567175691520422659261206595764239338495608811523091782666851109517544198654382021601072332752473858252310663219132) (8499241624463288487070941418682142324711117544199595912485668019059311843522633779693528839261167528934847526732737076695174757) := rfl
  have hBridge8 : q11EdgeS003G000082P08LogP6 = N3.frac (5529490841292004553203738074559564597796768429461023372855828178519452343618376468725969490065510468640675166905952278480589389801025390625) (80607662899201647102538779555079942553466319331574079329942455886447986725278547429731275977256937250442779958731331011766441586107380741724895397921) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1464173559801 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1464173559800 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G000082P08LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2563685187577 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2563685187576 rfl
  have hInt15 : (0 : Int) * 2563685187577 ≤ (364661932025 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 364661932025 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS003G000082P08LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2563685187577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8499241624463288487070941418682142324711117544199595912485668019059311843522633779693528839261167528934847526732737076695174757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (21789379858274411936926730990260106537867232223638636635228422291766221894649861053938680975854325358509356156583711574413891732150340393789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (364661932025 : Int) * (8557268242999567175691520422659261206595764239338495608811523091782666851109517544198654382021601072332752473858252310663219132 : Int) * (21789379858274411936926730990260106537867232223638636635228422291766221894649861053938680975854325358509356156583711574413891732150340393789 : Int) = (3120509970348399347526442452736670779856344060698580316666188624732368695332519682533114637353229472320673290803248593596369997781063502300 : Int) * 2563685187577 * 8499241624463288487070941418682142324711117544199595912485668019059311843522633779693528839261167528934847526732737076695174757 := rfl
  have hBridge21 : (q11EdgeS003G000082P08LogY * q11EdgeS003G000082P08LogH0) = N3.frac (3120509970348399347526442452736670779856344060698580316666188624732368695332519682533114637353229472320673290803248593596369997781063502300) (21789379858274411936926730990260106537867232223638636635228422291766221894649861053938680975854325358509356156583711574413891732150340393789) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (21789379858274411936926730990260106537867232223638636635228422291766221894649861053938680975854325358509356156583711574413891732150340393789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (21789379858274411936926730990260106537867232223638636635228422291766221894649861053938680975854325358509356156583711574413891732150340393789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (3120509970348399347526442452736670779856344060698580316666188624732368695332519682533114637353229472320673290803248593596369997781063502300 : Int) * (21789379858274411936926730990260106537867232223638636635228422291766221894649861053938680975854325358509356156583711574413891732150340393789 : Int) = (6241019940696798695052884905473341559712688121397160633332377249464737390665039365066229274706458944641346581606497187192739995562127004600 : Int) * 1 * 21789379858274411936926730990260106537867232223638636635228422291766221894649861053938680975854325358509356156583711574413891732150340393789 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS003G000082P08LogY * q11EdgeS003G000082P08LogH0)) = N3.frac (6241019940696798695052884905473341559712688121397160633332377249464737390665039365066229274706458944641346581606497187192739995562127004600) (21789379858274411936926730990260106537867232223638636635228422291766221894649861053938680975854325358509356156583711574413891732150340393789) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2563685187577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (80607662899201647102538779555079942553466319331574079329942455886447986725278547429731275977256937250442779958731331011766441586107380741724895397921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (206652671379883358295619489616581775128413685227118274825654603491864454660049738834964717480457505160825916964805468663847326991793513794113145848749802940827417 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (364661932025 : Int) * (5529490841292004553203738074559564597796768429461023372855828178519452343618376468725969490065510468640675166905952278480589389801025390625 : Int) * (206652671379883358295619489616581775128413685227118274825654603491864454660049738834964717480457505160825916964805468663847326991793513794113145848749802940827417 : Int) = (2016394813300085027556372029720944327175361633788781712579288245360340095668791342379409024538493091312371781864363899343182558345557749271392822265625 : Int) * 2563685187577 * 80607662899201647102538779555079942553466319331574079329942455886447986725278547429731275977256937250442779958731331011766441586107380741724895397921 := rfl
  have hBridge31 : (q11EdgeS003G000082P08LogY * q11EdgeS003G000082P08LogP6) = N3.frac (2016394813300085027556372029720944327175361633788781712579288245360340095668791342379409024538493091312371781864363899343182558345557749271392822265625) (206652671379883358295619489616581775128413685227118274825654603491864454660049738834964717480457505160825916964805468663847326991793513794113145848749802940827417) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2563685187577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2563685187577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (6572481741001717675130929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (364661932025 : Int) * (364661932025 : Int) * (6572481741001717675130929 : Int) = (132978324668205720600625 : Int) * 2563685187577 * 2563685187577 := rfl
  have hBridge36 : (q11EdgeS003G000082P08LogY * q11EdgeS003G000082P08LogY) = N3.frac (132978324668205720600625) (6572481741001717675130929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS003G000082P08LogY ^ 2) = (q11EdgeS003G000082P08LogY * q11EdgeS003G000082P08LogY) := pow_two q11EdgeS003G000082P08LogY
  have hBridge38 : (q11EdgeS003G000082P08LogY ^ 2) = N3.frac (132978324668205720600625) (6572481741001717675130929) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (6572481741001717675130929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (6572481741001717675130929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 6572481741001717675130929 - (132978324668205720600625 : Int) * 1) * (6572481741001717675130929 : Int) = (6439503416333511954530304 : Int) * 1 * 6572481741001717675130929 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS003G000082P08LogY ^ 2)) = N3.frac (6439503416333511954530304) (6572481741001717675130929) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (206652671379883358295619489616581775128413685227118274825654603491864454660049738834964717480457505160825916964805468663847326991793513794113145848749802940827417 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (6572481741001717675130929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (202471552723155397110775177840029915345330406218380155427230595525764234460438753839911325021783738050915042978598989361298850254043919207011457100790696920481792 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (6439503416333511954530304 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (2016394813300085027556372029720944327175361633788781712579288245360340095668791342379409024538493091312371781864363899343182558345557749271392822265625 : Int) * 6572481741001717675130929 * (202471552723155397110775177840029915345330406218380155427230595525764234460438753839911325021783738050915042978598989361298850254043919207011457100790696920481792 : Int) = (2016394813300085027556372029720944327175361633788781712579288245360340095668791342379409024538493091312371781864363899343182558345557749271392822265625 : Int) * 206652671379883358295619489616581775128413685227118274825654603491864454660049738834964717480457505160825916964805468663847326991793513794113145848749802940827417 * (6439503416333511954530304 : Int) := rfl
  have hBridge49 : ((q11EdgeS003G000082P08LogY * q11EdgeS003G000082P08LogP6) / ((1 : Rat) - (q11EdgeS003G000082P08LogY ^ 2))) = N3.frac (2016394813300085027556372029720944327175361633788781712579288245360340095668791342379409024538493091312371781864363899343182558345557749271392822265625) (202471552723155397110775177840029915345330406218380155427230595525764234460438753839911325021783738050915042978598989361298850254043919207011457100790696920481792) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (202471552723155397110775177840029915345330406218380155427230595525764234460438753839911325021783738050915042978598989361298850254043919207011457100790696920481792 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (101235776361577698555387588920014957672665203109190077713615297762882117230219376919955662510891869025457521489299494680649425127021959603505728550395348460240896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (2016394813300085027556372029720944327175361633788781712579288245360340095668791342379409024538493091312371781864363899343182558345557749271392822265625 : Int) * (101235776361577698555387588920014957672665203109190077713615297762882117230219376919955662510891869025457521489299494680649425127021959603505728550395348460240896 : Int) = (2016394813300085027556372029720944327175361633788781712579288245360340095668791342379409024538493091312371781864363899343182558345557749271392822265625 : Int) * 1 * 202471552723155397110775177840029915345330406218380155427230595525764234460438753839911325021783738050915042978598989361298850254043919207011457100790696920481792 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS003G000082P08LogY * q11EdgeS003G000082P08LogP6) / ((1 : Rat) - (q11EdgeS003G000082P08LogY ^ 2)))) = N3.frac (2016394813300085027556372029720944327175361633788781712579288245360340095668791342379409024538493091312371781864363899343182558345557749271392822265625) (101235776361577698555387588920014957672665203109190077713615297762882117230219376919955662510891869025457521489299494680649425127021959603505728550395348460240896) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge60 : (q11EdgeS003G000082P08LogK : Rat) = (0 : Rat) := by simp only [q11EdgeS003G000082P08LogK, Int.cast_ofNat, Int.cast_zero]
  have hBridge61 : (q11EdgeS003G000082P08LogK : Rat) = N3.frac (0) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (0 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS003G000082P08LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((732086779901 : Int) * 1099511627776 - (1464173559801 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS003G000082P08LogUp - q11EdgeS003G000082P08LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1464173559801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1464173559801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1464173559801 : Int) = (1 : Int) * 1099511627776 * (1464173559801 : Int) := rfl
  have hBridge76 : ((q11EdgeS003G000082P08LogUp - q11EdgeS003G000082P08LogDown) / q11EdgeS003G000082P08LogDown) = N3.frac (1) (1464173559801) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (21789379858274411936926730990260106537867232223638636635228422291766221894649861053938680975854325358509356156583711574413891732150340393789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (101235776361577698555387588920014957672665203109190077713615297762882117230219376919955662510891869025457521489299494680649425127021959603505728550395348460240896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (7795154779841482788764844346841151740795220639407635983948377927741923026726892022836586013338673914960229154676061090410005734780690889469941098380441831438548992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((6241019940696798695052884905473341559712688121397160633332377249464737390665039365066229274706458944641346581606497187192739995562127004600 : Int) * 101235776361577698555387588920014957672665203109190077713615297762882117230219376919955662510891869025457521489299494680649425127021959603505728550395348460240896 - (2016394813300085027556372029720944327175361633788781712579288245360340095668791342379409024538493091312371781864363899343182558345557749271392822265625 : Int) * 21789379858274411936926730990260106537867232223638636635228422291766221894649861053938680975854325358509356156583711574413891732150340393789) * (7795154779841482788764844346841151740795220639407635983948377927741923026726892022836586013338673914960229154676061090410005734780690889469941098380441831438548992 : Int) = (2232726068151549120250437116345572297269679934123106032391941606783218090616324396482178689751276353530155018382114524825551126718938724187307764967596707543735675 : Int) * 21789379858274411936926730990260106537867232223638636635228422291766221894649861053938680975854325358509356156583711574413891732150340393789 * 101235776361577698555387588920014957672665203109190077713615297762882117230219376919955662510891869025457521489299494680649425127021959603505728550395348460240896 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS003G000082P08LogY * q11EdgeS003G000082P08LogH0)) - ((2 : Rat) * ((q11EdgeS003G000082P08LogY * q11EdgeS003G000082P08LogP6) / ((1 : Rat) - (q11EdgeS003G000082P08LogY ^ 2))))) = N3.frac (2232726068151549120250437116345572297269679934123106032391941606783218090616324396482178689751276353530155018382114524825551126718938724187307764967596707543735675) (7795154779841482788764844346841151740795220639407635983948377927741923026726892022836586013338673914960229154676061090410005734780690889469941098380441831438548992) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (0 : Int) * (693147180559945309417 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS003G000082P08LogK : Rat) * L2.lo) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (7795154779841482788764844346841151740795220639407635983948377927741923026726892022836586013338673914960229154676061090410005734780690889469941098380441831438548992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (7795154779841482788764844346841151740795220639407635983948377927741923026726892022836586013338673914960229154676061090410005734780690889469941098380441831438548992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((2232726068151549120250437116345572297269679934123106032391941606783218090616324396482178689751276353530155018382114524825551126718938724187307764967596707543735675 : Int) * 1 + (0 : Int) * 7795154779841482788764844346841151740795220639407635983948377927741923026726892022836586013338673914960229154676061090410005734780690889469941098380441831438548992) * (7795154779841482788764844346841151740795220639407635983948377927741923026726892022836586013338673914960229154676061090410005734780690889469941098380441831438548992 : Int) = (2232726068151549120250437116345572297269679934123106032391941606783218090616324396482178689751276353530155018382114524825551126718938724187307764967596707543735675 : Int) * 7795154779841482788764844346841151740795220639407635983948377927741923026726892022836586013338673914960229154676061090410005734780690889469941098380441831438548992 * 1 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS003G000082P08LogY * q11EdgeS003G000082P08LogH0)) - ((2 : Rat) * ((q11EdgeS003G000082P08LogY * q11EdgeS003G000082P08LogP6) / ((1 : Rat) - (q11EdgeS003G000082P08LogY ^ 2))))) + ((q11EdgeS003G000082P08LogK : Rat) * L2.lo)) = N3.frac (2232726068151549120250437116345572297269679934123106032391941606783218090616324396482178689751276353530155018382114524825551126718938724187307764967596707543735675) (7795154779841482788764844346841151740795220639407635983948377927741923026726892022836586013338673914960229154676061090410005734780690889469941098380441831438548992) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (21789379858274411936926730990260106537867232223638636635228422291766221894649861053938680975854325358509356156583711574413891732150340393789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (101235776361577698555387588920014957672665203109190077713615297762882117230219376919955662510891869025457521489299494680649425127021959603505728550395348460240896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (7795154779841482788764844346841151740795220639407635983948377927741923026726892022836586013338673914960229154676061090410005734780690889469941098380441831438548992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((6241019940696798695052884905473341559712688121397160633332377249464737390665039365066229274706458944641346581606497187192739995562127004600 : Int) * 101235776361577698555387588920014957672665203109190077713615297762882117230219376919955662510891869025457521489299494680649425127021959603505728550395348460240896 + (2016394813300085027556372029720944327175361633788781712579288245360340095668791342379409024538493091312371781864363899343182558345557749271392822265625 : Int) * 21789379858274411936926730990260106537867232223638636635228422291766221894649861053938680975854325358509356156583711574413891732150340393789) * (7795154779841482788764844346841151740795220639407635983948377927741923026726892022836586013338673914960229154676061090410005734780690889469941098380441831438548992 : Int) = (2232726068462073921498650210589253589846705360508111723995413990520428480401816771215172556477705343309082954444219779232663167217788838172523658355391202172641925 : Int) * 21789379858274411936926730990260106537867232223638636635228422291766221894649861053938680975854325358509356156583711574413891732150340393789 * 101235776361577698555387588920014957672665203109190077713615297762882117230219376919955662510891869025457521489299494680649425127021959603505728550395348460240896 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS003G000082P08LogY * q11EdgeS003G000082P08LogH0)) + ((2 : Rat) * ((q11EdgeS003G000082P08LogY * q11EdgeS003G000082P08LogP6) / ((1 : Rat) - (q11EdgeS003G000082P08LogY ^ 2))))) = N3.frac (2232726068462073921498650210589253589846705360508111723995413990520428480401816771215172556477705343309082954444219779232663167217788838172523658355391202172641925) (7795154779841482788764844346841151740795220639407635983948377927741923026726892022836586013338673914960229154676061090410005734780690889469941098380441831438548992) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (7795154779841482788764844346841151740795220639407635983948377927741923026726892022836586013338673914960229154676061090410005734780690889469941098380441831438548992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1464173559801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (7795154779841482788764844346841151740795220639407635983948377927741923026726892022836586013338673914960229154676061090410005734780690889469941098380441831438548992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((2232726068462073921498650210589253589846705360508111723995413990520428480401816771215172556477705343309082954444219779232663167217788838172523658355391202172641925 : Int) * 1464173559801 + (1 : Int) * 7795154779841482788764844346841151740795220639407635983948377927741923026726892022836586013338673914960229154676061090410005734780690889469941098380441831438548992) * (7795154779841482788764844346841151740795220639407635983948377927741923026726892022836586013338673914960229154676061090410005734780690889469941098380441831438548992 : Int) = (2232726068467397849613361518778422362076471439206130741836655038838740789321727927445714796369480531321494499650260876335030074740542507028426691457419519557149317 : Int) * 7795154779841482788764844346841151740795220639407635983948377927741923026726892022836586013338673914960229154676061090410005734780690889469941098380441831438548992 * 1464173559801 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS003G000082P08LogY * q11EdgeS003G000082P08LogH0)) + ((2 : Rat) * ((q11EdgeS003G000082P08LogY * q11EdgeS003G000082P08LogP6) / ((1 : Rat) - (q11EdgeS003G000082P08LogY ^ 2))))) + ((q11EdgeS003G000082P08LogUp - q11EdgeS003G000082P08LogDown) / q11EdgeS003G000082P08LogDown)) = N3.frac (2232726068467397849613361518778422362076471439206130741836655038838740789321727927445714796369480531321494499650260876335030074740542507028426691457419519557149317) (7795154779841482788764844346841151740795220639407635983948377927741923026726892022836586013338673914960229154676061090410005734780690889469941098380441831438548992) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (0 : Int) * (693147180559945309418 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS003G000082P08LogK : Rat) * L2.hi) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (7795154779841482788764844346841151740795220639407635983948377927741923026726892022836586013338673914960229154676061090410005734780690889469941098380441831438548992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (7795154779841482788764844346841151740795220639407635983948377927741923026726892022836586013338673914960229154676061090410005734780690889469941098380441831438548992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((2232726068467397849613361518778422362076471439206130741836655038838740789321727927445714796369480531321494499650260876335030074740542507028426691457419519557149317 : Int) * 1 + (0 : Int) * 7795154779841482788764844346841151740795220639407635983948377927741923026726892022836586013338673914960229154676061090410005734780690889469941098380441831438548992) * (7795154779841482788764844346841151740795220639407635983948377927741923026726892022836586013338673914960229154676061090410005734780690889469941098380441831438548992 : Int) = (2232726068467397849613361518778422362076471439206130741836655038838740789321727927445714796369480531321494499650260876335030074740542507028426691457419519557149317 : Int) * 7795154779841482788764844346841151740795220639407635983948377927741923026726892022836586013338673914960229154676061090410005734780690889469941098380441831438548992 * 1 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS003G000082P08LogY * q11EdgeS003G000082P08LogH0)) + ((2 : Rat) * ((q11EdgeS003G000082P08LogY * q11EdgeS003G000082P08LogP6) / ((1 : Rat) - (q11EdgeS003G000082P08LogY ^ 2))))) + ((q11EdgeS003G000082P08LogUp - q11EdgeS003G000082P08LogDown) / q11EdgeS003G000082P08LogDown)) + ((q11EdgeS003G000082P08LogK : Rat) * L2.hi)) = N3.frac (2232726068467397849613361518778422362076471439206130741836655038838740789321727927445714796369480531321494499650260876335030074740542507028426691457419519557149317) (7795154779841482788764844346841151740795220639407635983948377927741923026726892022836586013338673914960229154676061090410005734780690889469941098380441831438548992) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (7795154779841482788764844346841151740795220639407635983948377927741923026726892022836586013338673914960229154676061090410005734780690889469941098380441831438548992 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (314927457235 : Int) * 7795154779841482788764844346841151740795220639407635983948377927741923026726892022836586013338673914960229154676061090410005734780690889469941098380441831438548992 ≤ (2232726068151549120250437116345572297269679934123106032391941606783218090616324396482178689751276353530155018382114524825551126718938724187307764967596707543735675 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2483673624849822057399370913844892008783123780958762612794661856970458707849514234210383118310794327888513827449932118800380481088476300431161175342314522599751680 rfl
  have hInt114 : (2232726068151549120250437116345572297269679934123106032391941606783218090616324396482178689751276353530155018382114524825551126718938724187307764967596707543735675 : Int) * 1099511627776 < ((314927457235 : Int)+1) * 7795154779841482788764844346841151740795220639407635983948377927741923026726892022836586013338673914960229154676061090410005734780690889469941098380441831438548992 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5311481154991660731365473432996259732012096858448873371153716070771464318877377788626202895027879587071715327226128971609625253692214589038779923038127308838797311 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS003G000082P08LogY * q11EdgeS003G000082P08LogH0)) - ((2 : Rat) * ((q11EdgeS003G000082P08LogY * q11EdgeS003G000082P08LogP6) / ((1 : Rat) - (q11EdgeS003G000082P08LogY ^ 2))))) + ((q11EdgeS003G000082P08LogK : Rat) * L2.lo))) = N3.frac (314927457235) 1099511627776 := root129_rdn_cert (314927457235 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (7795154779841482788764844346841151740795220639407635983948377927741923026726892022836586013338673914960229154676061090410005734780690889469941098380441831438548992 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((314927457280 : Int)-1) * 7795154779841482788764844346841151740795220639407635983948377927741923026726892022836586013338673914960229154676061090410005734780690889469941098380441831438548992 < (2232726068467397849613361518778422362076471439206130741836655038838740789321727927445714796369480531321494499650260876335030074740542507028426691457419519557149317 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6776213864634876534321288943496634107478891954209086076285373100420489748521867518131760608688523594193486708085916973597798236495966013780518781288955401128116223 rfl
  have hInt118 : (2232726068467397849613361518778422362076471439206130741836655038838740789321727927445714796369480531321494499650260876335030074740542507028426691457419519557149317 : Int) * 1099511627776 ≤ (314927457280 : Int) * 7795154779841482788764844346841151740795220639407635983948377927741923026726892022836586013338673914960229154676061090410005734780690889469941098380441831438548992 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1018940915206606254443555403344517633316328685198549907663004827321433278205024504704825404650150320766742446590144116812207498284724875689422317091486430310432768 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS003G000082P08LogY * q11EdgeS003G000082P08LogH0)) + ((2 : Rat) * ((q11EdgeS003G000082P08LogY * q11EdgeS003G000082P08LogP6) / ((1 : Rat) - (q11EdgeS003G000082P08LogY ^ 2))))) + ((q11EdgeS003G000082P08LogUp - q11EdgeS003G000082P08LogDown) / q11EdgeS003G000082P08LogDown)) + ((q11EdgeS003G000082P08LogK : Rat) * L2.hi))) = N3.frac (314927457280) 1099511627776 := root129_rup_cert (314927457280 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS003G000082P08LogPositive.lo = N3.frac (314927457235) (1099511627776) := rfl
  have hBridge121 : q11EdgeS003G000082P08LogPositive.hi = N3.frac (307546345) (1073741824) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (314927457235 : Int) * 1099511627776 = (314927457235 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS003G000082P08LogY * q11EdgeS003G000082P08LogH0)) - ((2 : Rat) * ((q11EdgeS003G000082P08LogY * q11EdgeS003G000082P08LogP6) / ((1 : Rat) - (q11EdgeS003G000082P08LogY ^ 2))))) + ((q11EdgeS003G000082P08LogK : Rat) * L2.lo))) = q11EdgeS003G000082P08LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1073741824 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (314927457280 : Int) * 1073741824 = (307546345 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS003G000082P08LogY * q11EdgeS003G000082P08LogH0)) + ((2 : Rat) * ((q11EdgeS003G000082P08LogY * q11EdgeS003G000082P08LogP6) / ((1 : Rat) - (q11EdgeS003G000082P08LogY ^ 2))))) + ((q11EdgeS003G000082P08LogUp - q11EdgeS003G000082P08LogDown) / q11EdgeS003G000082P08LogDown)) + ((q11EdgeS003G000082P08LogK : Rat) * L2.hi))) = q11EdgeS003G000082P08LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS003G000082P08LogValue : QI := ⟨((314927457235 : Rat) / 1099511627776), ((307546345 : Rat) / 1073741824)⟩
theorem q11EdgeS003G000082P08LogValue_exact : logI q11EdgeS003G000082P08LogArgument = q11EdgeS003G000082P08LogValue := by
  refine q11LogI082_exact q11EdgeS003G000082P08LogArgument q11EdgeS003G000082P08LogK q11EdgeS003G000082P08LogPositive q11EdgeS003G000082P08LogValue q11EdgeS003G000082P08LogK_exact q11EdgeS003G000082P08LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G000082P08LogArgument = N3.frac (33865907655284031937754529576887599373628401) (25431383460590469848806464288075360025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25431383460590469848806464288075360025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25431383460590469848806464288075360024999999 rfl
  have hInt7 : (0 : Int) * 25431383460590469848806464288075360025000000 < (33865907655284031937754529576887599373628401 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33865907655284031937754529576887599373628400 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G000082P08LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G000082P08LogPositive.lo = N3.frac (314927457235) (1099511627776) := rfl
  have hBridge10 : q11EdgeS003G000082P08LogPositive.hi = N3.frac (307546345) (1073741824) := rfl
  have hBridge11 : q11EdgeS003G000082P08LogValue.lo = N3.frac (314927457235) (1099511627776) := rfl
  have hBridge12 : q11EdgeS003G000082P08LogValue.hi = N3.frac (307546345) (1073741824) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (314927457235 : Int) * 1099511627776 = (314927457235 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS003G000082P08LogPositive.lo = q11EdgeS003G000082P08LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1073741824 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1073741824 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (307546345 : Int) * 1073741824 = (307546345 : Int) * 1073741824 := rfl
  have hBridge20 : q11EdgeS003G000082P08LogPositive.hi = q11EdgeS003G000082P08LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G000082P08AtanMagnitude : Rat := ((5721856029314330005799 : Rat) / 1061259268550000000000)
def q11EdgeS003G000082P08AtanReduced : Rat := ((1061259268550000000000 : Rat) / 5721856029314330005799)
def q11EdgeS003G000082P08AtanRatio : Rat := ((-1476818955114330005799 : Rat) / 23948683385807320023196)
def q11EdgeS003G000082P08AtanDown : Rat := ((-67802458579 : Rat) / 1099511627776)
def q11EdgeS003G000082P08AtanUp : Rat := ((-33901229289 : Rat) / 549755813888)
def q11EdgeS003G000082P08AtanIndex : Nat := 1
theorem q11EdgeS003G000082P08AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G000082P08AtanArgument = q11EdgeS003G000082P08AtanMagnitude := by
  have hBridge1 : q11EdgeS003G000082P08AtanArgument = N3.frac (5721856029314330005799) (1061259268550000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1061259268550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1061259268549999999999 rfl
  have hInt5 : (0 : Int) * 1061259268550000000000 ≤ (5721856029314330005799 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5721856029314330005799 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G000082P08AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G000082P08AtanMagnitude = N3.frac (5721856029314330005799) (1061259268550000000000) := rfl
  have hInt8 : (1061259268550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1061259268550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5721856029314330005799 : Int) * 1061259268550000000000 = (5721856029314330005799 : Int) * 1061259268550000000000 := rfl
  have hBridge11 : q11EdgeS003G000082P08AtanArgument = q11EdgeS003G000082P08AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G000082P08AtanReduced_exact : q11AtanPArg082 q11EdgeS003G000082P08AtanMagnitude = q11EdgeS003G000082P08AtanReduced := by
  have hBridge1 : q11EdgeS003G000082P08AtanMagnitude = N3.frac (5721856029314330005799) (1061259268550000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1061259268550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1061259268549999999999 rfl
  have hInt5 : (1 : Int) * 1061259268550000000000 < (5721856029314330005799 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4660596760764330005798 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G000082P08AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1061259268550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (5721856029314330005799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5721856029314330005799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 1061259268550000000000 * (5721856029314330005799 : Int) = (1061259268550000000000 : Int) * 1 * (5721856029314330005799 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G000082P08AtanMagnitude) = N3.frac (1061259268550000000000) (5721856029314330005799) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G000082P08AtanReduced = N3.frac (1061259268550000000000) (5721856029314330005799) := rfl
  have hInt14 : (5721856029314330005799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5721856029314330005799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1061259268550000000000 : Int) * 5721856029314330005799 = (1061259268550000000000 : Int) * 5721856029314330005799 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G000082P08AtanMagnitude) = q11EdgeS003G000082P08AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G000082P08AtanIndex_exact : atIdx q11EdgeS003G000082P08AtanReduced = q11EdgeS003G000082P08AtanIndex := by
  have hBridge1 : q11EdgeS003G000082P08AtanReduced = N3.frac (1061259268550000000000) (5721856029314330005799) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (5721856029314330005799 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5721856029314330005798 rfl
  have hInt12 : (1 : Int) * 5721856029314330005799 ≤ (1061259268550000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2768218119085669994201 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G000082P08AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (5721856029314330005799 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5721856029314330005798 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (1061259268550000000000 : Int) * 8 < (3 : Int) * 5721856029314330005799 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8675493939542990017396 rfl
  have hBridge25 : q11EdgeS003G000082P08AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS003G000082P08AtanIndex]
theorem q11EdgeS003G000082P08AtanRatio_exact : (q11EdgeS003G000082P08AtanReduced - (q11EdgeS003G000082P08AtanIndex : Rat) / 4) / (1 + q11EdgeS003G000082P08AtanReduced * ((q11EdgeS003G000082P08AtanIndex : Rat) / 4)) = q11EdgeS003G000082P08AtanRatio := by
  have hBridge1 : q11EdgeS003G000082P08AtanReduced = N3.frac (1061259268550000000000) (5721856029314330005799) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS003G000082P08AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS003G000082P08AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS003G000082P08AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G000082P08AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (5721856029314330005799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (22887424117257320023196 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1061259268550000000000 : Int) * 4 - (1 : Int) * 5721856029314330005799) * (22887424117257320023196 : Int) = (-1476818955114330005799 : Int) * 5721856029314330005799 * 4 := rfl
  have hBridge16 : (q11EdgeS003G000082P08AtanReduced - ((q11EdgeS003G000082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (-1476818955114330005799) (22887424117257320023196) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (5721856029314330005799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5721856029314330005799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1061259268550000000000 : Int) * (1 : Int) * (5721856029314330005799 : Int) = (265314817137500000000 : Int) * 5721856029314330005799 * 4 := rfl
  have hBridge22 : (q11EdgeS003G000082P08AtanReduced * ((q11EdgeS003G000082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (265314817137500000000) (5721856029314330005799) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (5721856029314330005799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5721856029314330005799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 5721856029314330005799 + (265314817137500000000 : Int) * 1) * (5721856029314330005799 : Int) = (5987170846451830005799 : Int) * 1 * 5721856029314330005799 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G000082P08AtanReduced * ((q11EdgeS003G000082P08AtanIndex : Rat) / (4 : Rat)))) = N3.frac (5987170846451830005799) (5721856029314330005799) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (22887424117257320023196 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (5721856029314330005799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (23948683385807320023196 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5987170846451830005799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-1476818955114330005799 : Int) * 5721856029314330005799 * (23948683385807320023196 : Int) = (-1476818955114330005799 : Int) * 22887424117257320023196 * (5987170846451830005799 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G000082P08AtanReduced - ((q11EdgeS003G000082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G000082P08AtanReduced * ((q11EdgeS003G000082P08AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-1476818955114330005799) (23948683385807320023196) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G000082P08AtanRatio = N3.frac (-1476818955114330005799) (23948683385807320023196) := rfl
  have hInt35 : (23948683385807320023196 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (23948683385807320023196 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-1476818955114330005799 : Int) * 23948683385807320023196 = (-1476818955114330005799 : Int) * 23948683385807320023196 := rfl
  have hBridge38 : ((q11EdgeS003G000082P08AtanReduced - ((q11EdgeS003G000082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G000082P08AtanReduced * ((q11EdgeS003G000082P08AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G000082P08AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G000082P08AtanDown_exact : rdn q11EdgeS003G000082P08AtanRatio = q11EdgeS003G000082P08AtanDown := by
  have hBridge1 : q11EdgeS003G000082P08AtanRatio = N3.frac (-1476818955114330005799) (23948683385807320023196) := rfl
  have hInt2 : 0 < (23948683385807320023196 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-67802458579 : Int) * 23948683385807320023196 ≤ (-1476818955114330005799 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19577827488046099725460 rfl
  have hInt4 : (-1476818955114330005799 : Int) * 1099511627776 < ((-67802458579 : Int)+1) * 23948683385807320023196 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4370855897761220297735 rfl
  have hBridge5 : (rdn q11EdgeS003G000082P08AtanRatio) = N3.frac (-67802458579) 1099511627776 := root129_rdn_cert (-67802458579 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G000082P08AtanDown = N3.frac (-67802458579) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-67802458579 : Int) * 1099511627776 = (-67802458579 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G000082P08AtanRatio) = q11EdgeS003G000082P08AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G000082P08AtanUp_exact : rup q11EdgeS003G000082P08AtanRatio = q11EdgeS003G000082P08AtanUp := by
  have hBridge1 : q11EdgeS003G000082P08AtanRatio = N3.frac (-1476818955114330005799) (23948683385807320023196) := rfl
  have hInt2 : 0 < (23948683385807320023196 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-67802458578 : Int)-1) * 23948683385807320023196 < (-1476818955114330005799 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19577827488046099725459 rfl
  have hInt4 : (-1476818955114330005799 : Int) * 1099511627776 ≤ (-67802458578 : Int) * 23948683385807320023196 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4370855897761220297736 rfl
  have hBridge5 : (rup q11EdgeS003G000082P08AtanRatio) = N3.frac (-67802458578) 1099511627776 := root129_rup_cert (-67802458578 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G000082P08AtanUp = N3.frac (-33901229289) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-67802458578 : Int) * 549755813888 = (-33901229289 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G000082P08AtanRatio) = q11EdgeS003G000082P08AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G000082P08AtanH0 : Rat := ((8936180108803611318510687720007318670937667571618358508963790579502482668605889242567763925386823607458888245578129828154093 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS003G000082P08AtanH1 : Rat := ((2461451376561985961234340203503160994054265981191133370366780706220913059822695509354096790100000667 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS003G000082P08AtanH2 : Rat := ((1221109027486636515931804357561437368159689960821023376847418134989386987293 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS003G000082P08AtanH3 : Rat := ((144262055134171011078818372569960892722821020891695 : Rat) / (693 * 2 ^ 160))
def q11EdgeS003G000082P08AtanH4 : Rat := ((13256809455256707825474767 : Rat) / (99 * 2 ^ 80))
def q11EdgeS003G000082P08AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G000082P08AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G000082P08AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G000082P08AtanP1 : Rat := ((4597173389357010699241 : Rat) / (1 * 2 ^ 80))
def q11EdgeS003G000082P08AtanP2 : Rat := ((21134003171812225493405472034870547757976081 : Rat) / (1 * 2 ^ 160))
def q11EdgeS003G000082P08AtanP3 : Rat := ((97156676992041823193281225510243616018326057461700234512762854521 : Rat) / (1 * 2 ^ 240))
def q11EdgeS003G000082P08AtanP4 : Rat := ((446646090066169207548056281399549720279152168051172098841865121971754689300353368118561 : Rat) / (1 * 2 ^ 320))
def q11EdgeS003G000082P08AtanP5 : Rat := ((2053309519712547763038924008269260078782587506185910436285690149132953700767293426490009483193625939200712201 : Rat) / (1 * 2 ^ 400))
def q11EdgeS003G000082P08AtanP6 : Rat := ((9439419884135948973024797772212795016191825806933598658028657052894009795120691592401109374909601020009323494633060804524210139441 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS003G000082P08AtanH6_exact : hsum (-q11EdgeS003G000082P08AtanDown ^ 2) 6 0 = q11EdgeS003G000082P08AtanH6 := by
  have hBridge1 : q11EdgeS003G000082P08AtanDown = N3.frac (-67802458579) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-67802458579 : Int) * (-67802458579 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4597173389357010699241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G000082P08AtanDown * q11EdgeS003G000082P08AtanDown) = N3.frac (4597173389357010699241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G000082P08AtanDown ^ 2) = (q11EdgeS003G000082P08AtanDown * q11EdgeS003G000082P08AtanDown) := pow_two q11EdgeS003G000082P08AtanDown
  have hBridge8 : (q11EdgeS003G000082P08AtanDown ^ 2) = N3.frac (4597173389357010699241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G000082P08AtanDown ^ 2)) = N3.frac (-4597173389357010699241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4597173389357010699241) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G000082P08AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G000082P08AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G000082P08AtanH5_exact : hsum (-q11EdgeS003G000082P08AtanDown ^ 2) 5 1 = q11EdgeS003G000082P08AtanH5 := by
  have hBridge1 : q11EdgeS003G000082P08AtanDown = N3.frac (-67802458579) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-67802458579 : Int) * (-67802458579 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4597173389357010699241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G000082P08AtanDown * q11EdgeS003G000082P08AtanDown) = N3.frac (4597173389357010699241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G000082P08AtanDown ^ 2) = (q11EdgeS003G000082P08AtanDown * q11EdgeS003G000082P08AtanDown) := pow_two q11EdgeS003G000082P08AtanDown
  have hBridge8 : (q11EdgeS003G000082P08AtanDown ^ 2) = N3.frac (4597173389357010699241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G000082P08AtanDown ^ 2)) = N3.frac (-4597173389357010699241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4597173389357010699241) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G000082P08AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G000082P08AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-4597173389357010699241 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G000082P08AtanDown ^ 2)) * q11EdgeS003G000082P08AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G000082P08AtanDown ^ 2)) * q11EdgeS003G000082P08AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G000082P08AtanDown ^ 2)) * q11EdgeS003G000082P08AtanH6)) = q11EdgeS003G000082P08AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G000082P08AtanDown ^ 2) 5 0 q11EdgeS003G000082P08AtanH6 q11EdgeS003G000082P08AtanH5 q11EdgeS003G000082P08AtanH6_exact hBridge33
private theorem root158SharedFracBridge_11e7420a1c8b6267 : q11EdgeS003G000082P08AtanH4 = N3.frac (13256809455256707825474767) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G000082P08AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G000082P08AtanH4_exact : hsum (-q11EdgeS003G000082P08AtanDown ^ 2) 4 2 = q11EdgeS003G000082P08AtanH4 := by
  have hBridge1 : q11EdgeS003G000082P08AtanDown = N3.frac (-67802458579) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-67802458579 : Int) * (-67802458579 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4597173389357010699241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G000082P08AtanDown * q11EdgeS003G000082P08AtanDown) = N3.frac (4597173389357010699241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G000082P08AtanDown ^ 2) = (q11EdgeS003G000082P08AtanDown * q11EdgeS003G000082P08AtanDown) := pow_two q11EdgeS003G000082P08AtanDown
  have hBridge8 : (q11EdgeS003G000082P08AtanDown ^ 2) = N3.frac (4597173389357010699241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G000082P08AtanDown ^ 2)) = N3.frac (-4597173389357010699241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4597173389357010699241) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G000082P08AtanH4 = N3.frac (13256809455256707825474767) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_11e7420a1c8b6267
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G000082P08AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-4597173389357010699241 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-4597173389357010699241 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G000082P08AtanDown ^ 2)) * q11EdgeS003G000082P08AtanH5) = N3.frac (-4597173389357010699241) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-4597173389357010699241 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13256809455256707825474767 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G000082P08AtanDown ^ 2)) * q11EdgeS003G000082P08AtanH5)) = N3.frac (13256809455256707825474767) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13256809455256707825474767 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13256809455256707825474767 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G000082P08AtanDown ^ 2)) * q11EdgeS003G000082P08AtanH5)) = q11EdgeS003G000082P08AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G000082P08AtanDown ^ 2) 4 1 q11EdgeS003G000082P08AtanH5 q11EdgeS003G000082P08AtanH4 q11EdgeS003G000082P08AtanH5_exact hBridge33
private theorem root158SharedFracBridge_a03fdd36a6f29074 : q11EdgeS003G000082P08AtanH3 = N3.frac (144262055134171011078818372569960892722821020891695) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G000082P08AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G000082P08AtanH3_exact : hsum (-q11EdgeS003G000082P08AtanDown ^ 2) 3 3 = q11EdgeS003G000082P08AtanH3 := by
  have hBridge1 : q11EdgeS003G000082P08AtanDown = N3.frac (-67802458579) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-67802458579 : Int) * (-67802458579 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4597173389357010699241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G000082P08AtanDown * q11EdgeS003G000082P08AtanDown) = N3.frac (4597173389357010699241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G000082P08AtanDown ^ 2) = (q11EdgeS003G000082P08AtanDown * q11EdgeS003G000082P08AtanDown) := pow_two q11EdgeS003G000082P08AtanDown
  have hBridge8 : (q11EdgeS003G000082P08AtanDown ^ 2) = N3.frac (4597173389357010699241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G000082P08AtanDown ^ 2)) = N3.frac (-4597173389357010699241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4597173389357010699241) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G000082P08AtanH3 = N3.frac (144262055134171011078818372569960892722821020891695) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_a03fdd36a6f29074
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G000082P08AtanH4 = N3.frac (13256809455256707825474767) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_11e7420a1c8b6267
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-4597173389357010699241 : Int) * (13256809455256707825474767 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-60943851655482546192346552707303746159471551847 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G000082P08AtanDown ^ 2)) * q11EdgeS003G000082P08AtanH4) = N3.frac (-60943851655482546192346552707303746159471551847) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-60943851655482546192346552707303746159471551847 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144262055134171011078818372569960892722821020891695 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G000082P08AtanDown ^ 2)) * q11EdgeS003G000082P08AtanH4)) = N3.frac (144262055134171011078818372569960892722821020891695) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144262055134171011078818372569960892722821020891695 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144262055134171011078818372569960892722821020891695 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G000082P08AtanDown ^ 2)) * q11EdgeS003G000082P08AtanH4)) = q11EdgeS003G000082P08AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G000082P08AtanDown ^ 2) 3 2 q11EdgeS003G000082P08AtanH4 q11EdgeS003G000082P08AtanH3 q11EdgeS003G000082P08AtanH4_exact hBridge33
private theorem root158SharedFracBridge_a74a4a81c7d64534 : q11EdgeS003G000082P08AtanH2 = N3.frac (1221109027486636515931804357561437368159689960821023376847418134989386987293) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G000082P08AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G000082P08AtanH2_exact : hsum (-q11EdgeS003G000082P08AtanDown ^ 2) 2 4 = q11EdgeS003G000082P08AtanH2 := by
  have hBridge1 : q11EdgeS003G000082P08AtanDown = N3.frac (-67802458579) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-67802458579 : Int) * (-67802458579 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4597173389357010699241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G000082P08AtanDown * q11EdgeS003G000082P08AtanDown) = N3.frac (4597173389357010699241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G000082P08AtanDown ^ 2) = (q11EdgeS003G000082P08AtanDown * q11EdgeS003G000082P08AtanDown) := pow_two q11EdgeS003G000082P08AtanDown
  have hBridge8 : (q11EdgeS003G000082P08AtanDown ^ 2) = N3.frac (4597173389357010699241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G000082P08AtanDown ^ 2)) = N3.frac (-4597173389357010699241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4597173389357010699241) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G000082P08AtanH2 = N3.frac (1221109027486636515931804357561437368159689960821023376847418134989386987293) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_a74a4a81c7d64534
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G000082P08AtanH3 = N3.frac (144262055134171011078818372569960892722821020891695) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_a03fdd36a6f29074
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-4597173389357010699241 : Int) * (144262055134171011078818372569960892722821020891695 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-663197680956764893884162090681032661751275942756112226170992501279703495 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G000082P08AtanDown ^ 2)) * q11EdgeS003G000082P08AtanH3) = N3.frac (-663197680956764893884162090681032661751275942756112226170992501279703495) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-663197680956764893884162090681032661751275942756112226170992501279703495 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1221109027486636515931804357561437368159689960821023376847418134989386987293 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G000082P08AtanDown ^ 2)) * q11EdgeS003G000082P08AtanH3)) = N3.frac (1221109027486636515931804357561437368159689960821023376847418134989386987293) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1221109027486636515931804357561437368159689960821023376847418134989386987293 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1221109027486636515931804357561437368159689960821023376847418134989386987293 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G000082P08AtanDown ^ 2)) * q11EdgeS003G000082P08AtanH3)) = q11EdgeS003G000082P08AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G000082P08AtanDown ^ 2) 2 3 q11EdgeS003G000082P08AtanH3 q11EdgeS003G000082P08AtanH2 q11EdgeS003G000082P08AtanH3_exact hBridge33
private theorem root158SharedFracBridge_d858f91d596d286e : q11EdgeS003G000082P08AtanH1 = N3.frac (2461451376561985961234340203503160994054265981191133370366780706220913059822695509354096790100000667) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G000082P08AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G000082P08AtanH1_exact : hsum (-q11EdgeS003G000082P08AtanDown ^ 2) 1 5 = q11EdgeS003G000082P08AtanH1 := by
  have hBridge1 : q11EdgeS003G000082P08AtanDown = N3.frac (-67802458579) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-67802458579 : Int) * (-67802458579 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4597173389357010699241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G000082P08AtanDown * q11EdgeS003G000082P08AtanDown) = N3.frac (4597173389357010699241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G000082P08AtanDown ^ 2) = (q11EdgeS003G000082P08AtanDown * q11EdgeS003G000082P08AtanDown) := pow_two q11EdgeS003G000082P08AtanDown
  have hBridge8 : (q11EdgeS003G000082P08AtanDown ^ 2) = N3.frac (4597173389357010699241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G000082P08AtanDown ^ 2)) = N3.frac (-4597173389357010699241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4597173389357010699241) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G000082P08AtanH1 = N3.frac (2461451376561985961234340203503160994054265981191133370366780706220913059822695509354096790100000667) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_d858f91d596d286e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G000082P08AtanH2 = N3.frac (1221109027486636515931804357561437368159689960821023376847418134989386987293) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_a74a4a81c7d64534
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-4597173389357010699241 : Int) * (1221109027486636515931804357561437368159689960821023376847418134989386987293 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-5613649926665183931909867122671698311857742130800578922052350813750723453944325922424420311744613 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G000082P08AtanDown ^ 2)) * q11EdgeS003G000082P08AtanH2) = N3.frac (-5613649926665183931909867122671698311857742130800578922052350813750723453944325922424420311744613) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-5613649926665183931909867122671698311857742130800578922052350813750723453944325922424420311744613 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2461451376561985961234340203503160994054265981191133370366780706220913059822695509354096790100000667 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G000082P08AtanDown ^ 2)) * q11EdgeS003G000082P08AtanH2)) = N3.frac (2461451376561985961234340203503160994054265981191133370366780706220913059822695509354096790100000667) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2461451376561985961234340203503160994054265981191133370366780706220913059822695509354096790100000667 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2461451376561985961234340203503160994054265981191133370366780706220913059822695509354096790100000667 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G000082P08AtanDown ^ 2)) * q11EdgeS003G000082P08AtanH2)) = q11EdgeS003G000082P08AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G000082P08AtanDown ^ 2) 1 4 q11EdgeS003G000082P08AtanH2 q11EdgeS003G000082P08AtanH1 q11EdgeS003G000082P08AtanH2_exact hBridge33
private theorem root158SharedFracBridge_e7ae325eca2cdb15 : q11EdgeS003G000082P08AtanH0 = N3.frac (8936180108803611318510687720007318670937667571618358508963790579502482668605889242567763925386823607458888245578129828154093) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G000082P08AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G000082P08AtanH0_exact : hsum (-q11EdgeS003G000082P08AtanDown ^ 2) 0 6 = q11EdgeS003G000082P08AtanH0 := by
  have hBridge1 : q11EdgeS003G000082P08AtanDown = N3.frac (-67802458579) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-67802458579 : Int) * (-67802458579 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4597173389357010699241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G000082P08AtanDown * q11EdgeS003G000082P08AtanDown) = N3.frac (4597173389357010699241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G000082P08AtanDown ^ 2) = (q11EdgeS003G000082P08AtanDown * q11EdgeS003G000082P08AtanDown) := pow_two q11EdgeS003G000082P08AtanDown
  have hBridge8 : (q11EdgeS003G000082P08AtanDown ^ 2) = N3.frac (4597173389357010699241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G000082P08AtanDown ^ 2)) = N3.frac (-4597173389357010699241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4597173389357010699241) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G000082P08AtanH0 = N3.frac (8936180108803611318510687720007318670937667571618358508963790579502482668605889242567763925386823607458888245578129828154093) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_e7ae325eca2cdb15
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G000082P08AtanH1 = N3.frac (2461451376561985961234340203503160994054265981191133370366780706220913059822695509354096790100000667) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_d858f91d596d286e
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-4597173389357010699241 : Int) * (2461451376561985961234340203503160994054265981191133370366780706220913059822695509354096790100000667 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-11315718767526944647072210983117473614763000534900962994444090910861341682465496823957223728853978466516245307440236393747 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G000082P08AtanDown ^ 2)) * q11EdgeS003G000082P08AtanH1) = N3.frac (-11315718767526944647072210983117473614763000534900962994444090910861341682465496823957223728853978466516245307440236393747) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-11315718767526944647072210983117473614763000534900962994444090910861341682465496823957223728853978466516245307440236393747 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8936180108803611318510687720007318670937667571618358508963790579502482668605889242567763925386823607458888245578129828154093 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G000082P08AtanDown ^ 2)) * q11EdgeS003G000082P08AtanH1)) = N3.frac (8936180108803611318510687720007318670937667571618358508963790579502482668605889242567763925386823607458888245578129828154093) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8936180108803611318510687720007318670937667571618358508963790579502482668605889242567763925386823607458888245578129828154093 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8936180108803611318510687720007318670937667571618358508963790579502482668605889242567763925386823607458888245578129828154093 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G000082P08AtanDown ^ 2)) * q11EdgeS003G000082P08AtanH1)) = q11EdgeS003G000082P08AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G000082P08AtanDown ^ 2) 0 5 q11EdgeS003G000082P08AtanH1 q11EdgeS003G000082P08AtanH0 q11EdgeS003G000082P08AtanH1_exact hBridge33
theorem q11EdgeS003G000082P08AtanP0_exact : (q11EdgeS003G000082P08AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G000082P08AtanP0 := by
  have hBridge1 : q11EdgeS003G000082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G000082P08AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_79667d10fbfac19d : q11EdgeS003G000082P08AtanP1 = N3.frac (4597173389357010699241) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G000082P08AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G000082P08AtanP1_exact : (q11EdgeS003G000082P08AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G000082P08AtanP1 := by
  have hBridge1 : q11EdgeS003G000082P08AtanP1 = N3.frac (4597173389357010699241) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_79667d10fbfac19d
  have hBridge2 : q11EdgeS003G000082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G000082P08AtanDown = N3.frac (-67802458579) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-67802458579 : Int) * (-67802458579 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4597173389357010699241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G000082P08AtanDown * q11EdgeS003G000082P08AtanDown) = N3.frac (4597173389357010699241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G000082P08AtanDown ^ 2) = (q11EdgeS003G000082P08AtanDown * q11EdgeS003G000082P08AtanDown) := pow_two q11EdgeS003G000082P08AtanDown
  have hBridge10 : (q11EdgeS003G000082P08AtanDown ^ 2) = N3.frac (4597173389357010699241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (4597173389357010699241 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4597173389357010699241 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G000082P08AtanP0 * (q11EdgeS003G000082P08AtanDown ^ 2)) = N3.frac (4597173389357010699241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4597173389357010699241 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (4597173389357010699241 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G000082P08AtanP0 * (q11EdgeS003G000082P08AtanDown ^ 2)) = q11EdgeS003G000082P08AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G000082P08AtanDown ^ 2) 0 q11EdgeS003G000082P08AtanP0 q11EdgeS003G000082P08AtanP1 q11EdgeS003G000082P08AtanP0_exact hBridge19
private theorem root158SharedFracBridge_f319feb9958fe374 : q11EdgeS003G000082P08AtanP2 = N3.frac (21134003171812225493405472034870547757976081) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G000082P08AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G000082P08AtanP2_exact : (q11EdgeS003G000082P08AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G000082P08AtanP2 := by
  have hBridge1 : q11EdgeS003G000082P08AtanP2 = N3.frac (21134003171812225493405472034870547757976081) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_f319feb9958fe374
  have hBridge2 : q11EdgeS003G000082P08AtanP1 = N3.frac (4597173389357010699241) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_79667d10fbfac19d
  have hBridge3 : q11EdgeS003G000082P08AtanDown = N3.frac (-67802458579) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-67802458579 : Int) * (-67802458579 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4597173389357010699241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G000082P08AtanDown * q11EdgeS003G000082P08AtanDown) = N3.frac (4597173389357010699241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G000082P08AtanDown ^ 2) = (q11EdgeS003G000082P08AtanDown * q11EdgeS003G000082P08AtanDown) := pow_two q11EdgeS003G000082P08AtanDown
  have hBridge10 : (q11EdgeS003G000082P08AtanDown ^ 2) = N3.frac (4597173389357010699241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4597173389357010699241 : Int) * (4597173389357010699241 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (21134003171812225493405472034870547757976081 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G000082P08AtanP1 * (q11EdgeS003G000082P08AtanDown ^ 2)) = N3.frac (21134003171812225493405472034870547757976081) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (21134003171812225493405472034870547757976081 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (21134003171812225493405472034870547757976081 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G000082P08AtanP1 * (q11EdgeS003G000082P08AtanDown ^ 2)) = q11EdgeS003G000082P08AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G000082P08AtanDown ^ 2) 1 q11EdgeS003G000082P08AtanP1 q11EdgeS003G000082P08AtanP2 q11EdgeS003G000082P08AtanP1_exact hBridge19
private theorem root158SharedFracBridge_639172e86ddc4321 : q11EdgeS003G000082P08AtanP3 = N3.frac (97156676992041823193281225510243616018326057461700234512762854521) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G000082P08AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G000082P08AtanP3_exact : (q11EdgeS003G000082P08AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G000082P08AtanP3 := by
  have hBridge1 : q11EdgeS003G000082P08AtanP3 = N3.frac (97156676992041823193281225510243616018326057461700234512762854521) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_639172e86ddc4321
  have hBridge2 : q11EdgeS003G000082P08AtanP2 = N3.frac (21134003171812225493405472034870547757976081) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_f319feb9958fe374
  have hBridge3 : q11EdgeS003G000082P08AtanDown = N3.frac (-67802458579) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-67802458579 : Int) * (-67802458579 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4597173389357010699241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G000082P08AtanDown * q11EdgeS003G000082P08AtanDown) = N3.frac (4597173389357010699241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G000082P08AtanDown ^ 2) = (q11EdgeS003G000082P08AtanDown * q11EdgeS003G000082P08AtanDown) := pow_two q11EdgeS003G000082P08AtanDown
  have hBridge10 : (q11EdgeS003G000082P08AtanDown ^ 2) = N3.frac (4597173389357010699241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (21134003171812225493405472034870547757976081 : Int) * (4597173389357010699241 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (97156676992041823193281225510243616018326057461700234512762854521 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G000082P08AtanP2 * (q11EdgeS003G000082P08AtanDown ^ 2)) = N3.frac (97156676992041823193281225510243616018326057461700234512762854521) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (97156676992041823193281225510243616018326057461700234512762854521 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (97156676992041823193281225510243616018326057461700234512762854521 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G000082P08AtanP2 * (q11EdgeS003G000082P08AtanDown ^ 2)) = q11EdgeS003G000082P08AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G000082P08AtanDown ^ 2) 2 q11EdgeS003G000082P08AtanP2 q11EdgeS003G000082P08AtanP3 q11EdgeS003G000082P08AtanP2_exact hBridge19
private theorem root158SharedFracBridge_54e160111d451176 : q11EdgeS003G000082P08AtanP4 = N3.frac (446646090066169207548056281399549720279152168051172098841865121971754689300353368118561) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G000082P08AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G000082P08AtanP4_exact : (q11EdgeS003G000082P08AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G000082P08AtanP4 := by
  have hBridge1 : q11EdgeS003G000082P08AtanP4 = N3.frac (446646090066169207548056281399549720279152168051172098841865121971754689300353368118561) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_54e160111d451176
  have hBridge2 : q11EdgeS003G000082P08AtanP3 = N3.frac (97156676992041823193281225510243616018326057461700234512762854521) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_639172e86ddc4321
  have hBridge3 : q11EdgeS003G000082P08AtanDown = N3.frac (-67802458579) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-67802458579 : Int) * (-67802458579 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4597173389357010699241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G000082P08AtanDown * q11EdgeS003G000082P08AtanDown) = N3.frac (4597173389357010699241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G000082P08AtanDown ^ 2) = (q11EdgeS003G000082P08AtanDown * q11EdgeS003G000082P08AtanDown) := pow_two q11EdgeS003G000082P08AtanDown
  have hBridge10 : (q11EdgeS003G000082P08AtanDown ^ 2) = N3.frac (4597173389357010699241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (97156676992041823193281225510243616018326057461700234512762854521 : Int) * (4597173389357010699241 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (446646090066169207548056281399549720279152168051172098841865121971754689300353368118561 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G000082P08AtanP3 * (q11EdgeS003G000082P08AtanDown ^ 2)) = N3.frac (446646090066169207548056281399549720279152168051172098841865121971754689300353368118561) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (446646090066169207548056281399549720279152168051172098841865121971754689300353368118561 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (446646090066169207548056281399549720279152168051172098841865121971754689300353368118561 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G000082P08AtanP3 * (q11EdgeS003G000082P08AtanDown ^ 2)) = q11EdgeS003G000082P08AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G000082P08AtanDown ^ 2) 3 q11EdgeS003G000082P08AtanP3 q11EdgeS003G000082P08AtanP4 q11EdgeS003G000082P08AtanP3_exact hBridge19
private theorem root158SharedFracBridge_959b962404ee5092 : q11EdgeS003G000082P08AtanP5 = N3.frac (2053309519712547763038924008269260078782587506185910436285690149132953700767293426490009483193625939200712201) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G000082P08AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G000082P08AtanP5_exact : (q11EdgeS003G000082P08AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G000082P08AtanP5 := by
  have hBridge1 : q11EdgeS003G000082P08AtanP5 = N3.frac (2053309519712547763038924008269260078782587506185910436285690149132953700767293426490009483193625939200712201) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_959b962404ee5092
  have hBridge2 : q11EdgeS003G000082P08AtanP4 = N3.frac (446646090066169207548056281399549720279152168051172098841865121971754689300353368118561) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_54e160111d451176
  have hBridge3 : q11EdgeS003G000082P08AtanDown = N3.frac (-67802458579) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-67802458579 : Int) * (-67802458579 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4597173389357010699241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G000082P08AtanDown * q11EdgeS003G000082P08AtanDown) = N3.frac (4597173389357010699241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G000082P08AtanDown ^ 2) = (q11EdgeS003G000082P08AtanDown * q11EdgeS003G000082P08AtanDown) := pow_two q11EdgeS003G000082P08AtanDown
  have hBridge10 : (q11EdgeS003G000082P08AtanDown ^ 2) = N3.frac (4597173389357010699241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (446646090066169207548056281399549720279152168051172098841865121971754689300353368118561 : Int) * (4597173389357010699241 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (2053309519712547763038924008269260078782587506185910436285690149132953700767293426490009483193625939200712201 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G000082P08AtanP4 * (q11EdgeS003G000082P08AtanDown ^ 2)) = N3.frac (2053309519712547763038924008269260078782587506185910436285690149132953700767293426490009483193625939200712201) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2053309519712547763038924008269260078782587506185910436285690149132953700767293426490009483193625939200712201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (2053309519712547763038924008269260078782587506185910436285690149132953700767293426490009483193625939200712201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G000082P08AtanP4 * (q11EdgeS003G000082P08AtanDown ^ 2)) = q11EdgeS003G000082P08AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G000082P08AtanDown ^ 2) 4 q11EdgeS003G000082P08AtanP4 q11EdgeS003G000082P08AtanP5 q11EdgeS003G000082P08AtanP4_exact hBridge19
private theorem root158SharedFracBridge_5f59550b0335f27f : q11EdgeS003G000082P08AtanP6 = N3.frac (9439419884135948973024797772212795016191825806933598658028657052894009795120691592401109374909601020009323494633060804524210139441) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS003G000082P08AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G000082P08AtanP6_exact : (q11EdgeS003G000082P08AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G000082P08AtanP6 := by
  have hBridge1 : q11EdgeS003G000082P08AtanP6 = N3.frac (9439419884135948973024797772212795016191825806933598658028657052894009795120691592401109374909601020009323494633060804524210139441) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_5f59550b0335f27f
  have hBridge2 : q11EdgeS003G000082P08AtanP5 = N3.frac (2053309519712547763038924008269260078782587506185910436285690149132953700767293426490009483193625939200712201) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_959b962404ee5092
  have hBridge3 : q11EdgeS003G000082P08AtanDown = N3.frac (-67802458579) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-67802458579 : Int) * (-67802458579 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4597173389357010699241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G000082P08AtanDown * q11EdgeS003G000082P08AtanDown) = N3.frac (4597173389357010699241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G000082P08AtanDown ^ 2) = (q11EdgeS003G000082P08AtanDown * q11EdgeS003G000082P08AtanDown) := pow_two q11EdgeS003G000082P08AtanDown
  have hBridge10 : (q11EdgeS003G000082P08AtanDown ^ 2) = N3.frac (4597173389357010699241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2053309519712547763038924008269260078782587506185910436285690149132953700767293426490009483193625939200712201 : Int) * (4597173389357010699241 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (9439419884135948973024797772212795016191825806933598658028657052894009795120691592401109374909601020009323494633060804524210139441 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G000082P08AtanP5 * (q11EdgeS003G000082P08AtanDown ^ 2)) = N3.frac (9439419884135948973024797772212795016191825806933598658028657052894009795120691592401109374909601020009323494633060804524210139441) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9439419884135948973024797772212795016191825806933598658028657052894009795120691592401109374909601020009323494633060804524210139441 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (9439419884135948973024797772212795016191825806933598658028657052894009795120691592401109374909601020009323494633060804524210139441 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G000082P08AtanP5 * (q11EdgeS003G000082P08AtanDown ^ 2)) = q11EdgeS003G000082P08AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G000082P08AtanDown ^ 2) 5 q11EdgeS003G000082P08AtanP5 q11EdgeS003G000082P08AtanP6 q11EdgeS003G000082P08AtanP5_exact hBridge19
def q11EdgeS003G000082P08AtanSeries : QI := ⟨((-9522267135288286939158206819472614819122335612029522460291652679332577645418312480839649869396354281745846055937360606915278185339742071374911724091397547032571 : Rat) / (45045 * 2 ^ 520)), ((-9522267135147663340399204321267580794692228153942163830949457154362009000393808637637296835563626856037648106615807354616650804030852978314103873048073875685381 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS003G000082P08AtanShifted : QI := ⟨((2704093286324124221855295042173661812625479539891811999764599102337456598496772654311999484051089307397068225195972271921537899450568378540536839390192073862753748102582972149 : Rat) / (4295825958251953125 * 2 ^ 520)), ((2704093286337535133326492867491580336322518875102800996920179359568742059654636028041835549966089731074136806618315380358845228023367903640395124435126433181270231133319254283 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS003G000082P08AtanPositive : QI := ⟨((20457279692122961796646475760373818120606913938829125560967602967103875094530065624566770397733797620412540019379537714051383987436364191766708647543488510962214688598826757877 : Rat) / (4295825958251953125 * 2 ^ 520)), ((20457279692136372708191398525658077499571325338986914160028982544817165482409066428134551637078322326751967051456290998868122161352426688565872028248977574045774763392194760971 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS003G000082P08AtanValue : QI := ⟨((5958861905 : Rat) / 4294967296), ((762734323841 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_49ebc3d5bdbabbcb : q11EdgeS003G000082P08AtanSeries.lo = N3.frac (-9522267135288286939158206819472614819122335612029522460291652679332577645418312480839649869396354281745846055937360606915278185339742071374911724091397547032571) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G000082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_3d24e608cf3ca030 : q11EdgeS003G000082P08AtanSeries.hi = N3.frac (-9522267135147663340399204321267580794692228153942163830949457154362009000393808637637296835563626856037648106615807354616650804030852978314103873048073875685381) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G000082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G000082P08AtanSeries_exact : atser q11EdgeS003G000082P08AtanRatio = q11EdgeS003G000082P08AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G000082P08AtanRatio q11EdgeS003G000082P08AtanDown q11EdgeS003G000082P08AtanUp q11EdgeS003G000082P08AtanH0 q11EdgeS003G000082P08AtanP6 q11EdgeS003G000082P08AtanSeries
    q11EdgeS003G000082P08AtanDown_exact q11EdgeS003G000082P08AtanUp_exact q11EdgeS003G000082P08AtanH0_exact q11EdgeS003G000082P08AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G000082P08AtanDown = N3.frac (-67802458579) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G000082P08AtanUp = N3.frac (-33901229289) (549755813888) := rfl
  have hBridge6 : q11EdgeS003G000082P08AtanH0 = N3.frac (8936180108803611318510687720007318670937667571618358508963790579502482668605889242567763925386823607458888245578129828154093) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_e7ae325eca2cdb15
  have hBridge7 : q11EdgeS003G000082P08AtanP6 = N3.frac (9439419884135948973024797772212795016191825806933598658028657052894009795120691592401109374909601020009323494633060804524210139441) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_5f59550b0335f27f
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-67802458579 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 67802458578 rfl
  have hBridge11 : q11EdgeS003G000082P08AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-67802458579 : Int) * (8936180108803611318510687720007318670937667571618358508963790579502482668605889242567763925386823607458888245578129828154093 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (-605894981681640569668936480104600173763104536615525268799989610977547487565816189044662497151690554197110625716201127581702278661813847 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G000082P08AtanDown * q11EdgeS003G000082P08AtanH0) = N3.frac (-605894981681640569668936480104600173763104536615525268799989610977547487565816189044662497151690554197110625716201127581702278661813847) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS003G000082P08AtanDown) = N3.frac (67802458579) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-67802458579) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (67802458579 : Int) * (9439419884135948973024797772212795016191825806933598658028657052894009795120691592401109374909601020009323494633060804524210139441 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (640015875703916659448371439290309511259163903592998574014398005623842311210890967999609769545956805028598306438669634002741173782140216714339 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS003G000082P08AtanDown) * q11EdgeS003G000082P08AtanP6) = N3.frac (640015875703916659448371439290309511259163903592998574014398005623842311210890967999609769545956805028598306438669634002741173782140216714339) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (640015875703916659448371439290309511259163903592998574014398005623842311210890967999609769545956805028598306438669634002741173782140216714339 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (640015875703916659448371439290309511259163903592998574014398005623842311210890967999609769545956805028598306438669634002741173782140216714339 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS003G000082P08AtanDown) * q11EdgeS003G000082P08AtanP6) / (13 : Rat)) = N3.frac (640015875703916659448371439290309511259163903592998574014398005623842311210890967999609769545956805028598306438669634002741173782140216714339) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-605894981681640569668936480104600173763104536615525268799989610977547487565816189044662497151690554197110625716201127581702278661813847 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (640015875703916659448371439290309511259163903592998574014398005623842311210890967999609769545956805028598306438669634002741173782140216714339 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-9522267135288286939158206819472614819122335612029522460291652679332577645418312480839649869396354281745846055937360606915278185339742071374911724091397547032571 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS003G000082P08AtanDown * q11EdgeS003G000082P08AtanH0) - (((-q11EdgeS003G000082P08AtanDown) * q11EdgeS003G000082P08AtanP6) / (13 : Rat))) = N3.frac (-9522267135288286939158206819472614819122335612029522460291652679332577645418312480839649869396354281745846055937360606915278185339742071374911724091397547032571) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-605894981681640569668936480104600173763104536615525268799989610977547487565816189044662497151690554197110625716201127581702278661813847 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (640015875703916659448371439290309511259163903592998574014398005623842311210890967999609769545956805028598306438669634002741173782140216714339 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-9522267135288282503848188191330164841908261330184609434285800779852459725640133507612433177921946044450143102456701758729014565359178432378577413859695716663301 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS003G000082P08AtanDown * q11EdgeS003G000082P08AtanH0) + (((-q11EdgeS003G000082P08AtanDown) * q11EdgeS003G000082P08AtanP6) / (13 : Rat))) = N3.frac (-9522267135288282503848188191330164841908261330184609434285800779852459725640133507612433177921946044450143102456701758729014565359178432378577413859695716663301) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-33901229289 : Int) * 1099511627776 - (-67802458579 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS003G000082P08AtanUp - q11EdgeS003G000082P08AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-9522267135288282503848188191330164841908261330184609434285800779852459725640133507612433177921946044450143102456701758729014565359178432378577413859695716663301 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-9522267135147663340399204321267580794692228153942163830949457154362009000393808637637296835563626856037648106615807354616650804030852978314103873048073875685381 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS003G000082P08AtanDown * q11EdgeS003G000082P08AtanH0) + (((-q11EdgeS003G000082P08AtanDown) * q11EdgeS003G000082P08AtanP6) / (13 : Rat))) + (q11EdgeS003G000082P08AtanUp - q11EdgeS003G000082P08AtanDown)) = N3.frac (-9522267135147663340399204321267580794692228153942163830949457154362009000393808637637296835563626856037648106615807354616650804030852978314103873048073875685381) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS003G000082P08AtanSeries.lo = N3.frac (-9522267135288286939158206819472614819122335612029522460291652679332577645418312480839649869396354281745846055937360606915278185339742071374911724091397547032571) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_49ebc3d5bdbabbcb
  have hBridge53 : q11EdgeS003G000082P08AtanSeries.hi = N3.frac (-9522267135147663340399204321267580794692228153942163830949457154362009000393808637637296835563626856037648106615807354616650804030852978314103873048073875685381) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3d24e608cf3ca030
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-9522267135288286939158206819472614819122335612029522460291652679332577645418312480839649869396354281745846055937360606915278185339742071374911724091397547032571 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-9522267135288286939158206819472614819122335612029522460291652679332577645418312480839649869396354281745846055937360606915278185339742071374911724091397547032571 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS003G000082P08AtanDown * q11EdgeS003G000082P08AtanH0) - (((-q11EdgeS003G000082P08AtanDown) * q11EdgeS003G000082P08AtanP6) / (13 : Rat))) = q11EdgeS003G000082P08AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-9522267135147663340399204321267580794692228153942163830949457154362009000393808637637296835563626856037648106615807354616650804030852978314103873048073875685381 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-9522267135147663340399204321267580794692228153942163830949457154362009000393808637637296835563626856037648106615807354616650804030852978314103873048073875685381 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS003G000082P08AtanDown * q11EdgeS003G000082P08AtanH0) + (((-q11EdgeS003G000082P08AtanDown) * q11EdgeS003G000082P08AtanP6) / (13 : Rat))) + (q11EdgeS003G000082P08AtanUp - q11EdgeS003G000082P08AtanDown)) = q11EdgeS003G000082P08AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_93e3324270f31078 : q11EdgeS003G000082P08AtanShifted.lo = N3.frac (2704093286324124221855295042173661812625479539891811999764599102337456598496772654311999484051089307397068225195972271921537899450568378540536839390192073862753748102582972149) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G000082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_95256a34b528bf0f : q11EdgeS003G000082P08AtanShifted.hi = N3.frac (2704093286337535133326492867491580336322518875102800996920179359568742059654636028041835549966089731074136806618315380358845228023367903640395124435126433181270231133319254283) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G000082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G000082P08AtanShifted_exact : atanS q11EdgeS003G000082P08AtanReduced = q11EdgeS003G000082P08AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G000082P08AtanReduced q11EdgeS003G000082P08AtanRatio q11EdgeS003G000082P08AtanIndex q11EdgeS003G000082P08AtanSeries q11EdgeS003G000082P08AtanShifted
    q11EdgeS003G000082P08AtanIndex_exact q11EdgeS003G000082P08AtanRatio_exact q11EdgeS003G000082P08AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G000082P08AtanSeries.lo = N3.frac (-9522267135288286939158206819472614819122335612029522460291652679332577645418312480839649869396354281745846055937360606915278185339742071374911724091397547032571) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_49ebc3d5bdbabbcb
  have hBridge9 : q11EdgeS003G000082P08AtanSeries.hi = N3.frac (-9522267135147663340399204321267580794692228153942163830949457154362009000393808637637296835563626856037648106615807354616650804030852978314103873048073875685381) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3d24e608cf3ca030
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-9522267135288286939158206819472614819122335612029522460291652679332577645418312480839649869396354281745846055937360606915278185339742071374911724091397547032571 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (2704093286324124221855295042173661812625479539891811999764599102337456598496772654311999484051089307397068225195972271921537899450568378540536839390192073862753748102582972149 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS003G000082P08AtanSeries.lo) = N3.frac (2704093286324124221855295042173661812625479539891811999764599102337456598496772654311999484051089307397068225195972271921537899450568378540536839390192073862753748102582972149) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-9522267135147663340399204321267580794692228153942163830949457154362009000393808637637296835563626856037648106615807354616650804030852978314103873048073875685381 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (2704093286337535133326492867491580336322518875102800996920179359568742059654636028041835549966089731074136806618315380358845228023367903640395124435126433181270231133319254283 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS003G000082P08AtanSeries.hi) = N3.frac (2704093286337535133326492867491580336322518875102800996920179359568742059654636028041835549966089731074136806618315380358845228023367903640395124435126433181270231133319254283) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G000082P08AtanShifted.lo = N3.frac (2704093286324124221855295042173661812625479539891811999764599102337456598496772654311999484051089307397068225195972271921537899450568378540536839390192073862753748102582972149) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_93e3324270f31078
  have hBridge21 : q11EdgeS003G000082P08AtanShifted.hi = N3.frac (2704093286337535133326492867491580336322518875102800996920179359568742059654636028041835549966089731074136806618315380358845228023367903640395124435126433181270231133319254283) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_95256a34b528bf0f
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (2704093286324124221855295042173661812625479539891811999764599102337456598496772654311999484051089307397068225195972271921537899450568378540536839390192073862753748102582972149 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (2704093286324124221855295042173661812625479539891811999764599102337456598496772654311999484051089307397068225195972271921537899450568378540536839390192073862753748102582972149 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS003G000082P08AtanSeries.lo) = q11EdgeS003G000082P08AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (2704093286337535133326492867491580336322518875102800996920179359568742059654636028041835549966089731074136806618315380358845228023367903640395124435126433181270231133319254283 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (2704093286337535133326492867491580336322518875102800996920179359568742059654636028041835549966089731074136806618315380358845228023367903640395124435126433181270231133319254283 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS003G000082P08AtanSeries.hi) = q11EdgeS003G000082P08AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G000082P08AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_77d3af278562a093 : q11EdgeS003G000082P08AtanPositive.lo = N3.frac (20457279692122961796646475760373818120606913938829125560967602967103875094530065624566770397733797620412540019379537714051383987436364191766708647543488510962214688598826757877) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G000082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8f2ce24eff38ac18 : q11EdgeS003G000082P08AtanPositive.hi = N3.frac (20457279692136372708191398525658077499571325338986914160028982544817165482409066428134551637078322326751967051456290998868122161352426688565872028248977574045774763392194760971) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G000082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G000082P08AtanPositive_exact : atanP q11EdgeS003G000082P08AtanMagnitude = q11EdgeS003G000082P08AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G000082P08AtanMagnitude q11EdgeS003G000082P08AtanReduced q11EdgeS003G000082P08AtanShifted q11EdgeS003G000082P08AtanPositive
    q11EdgeS003G000082P08AtanReduced_exact q11EdgeS003G000082P08AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G000082P08AtanMagnitude = N3.frac (5721856029314330005799) (1061259268550000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1061259268550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1061259268549999999999 rfl
  have hInt7 : (1 : Int) * 1061259268550000000000 < (5721856029314330005799 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4660596760764330005798 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G000082P08AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G000082P08AtanShifted.lo = N3.frac (2704093286324124221855295042173661812625479539891811999764599102337456598496772654311999484051089307397068225195972271921537899450568378540536839390192073862753748102582972149) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_93e3324270f31078
  have hBridge24 : q11EdgeS003G000082P08AtanShifted.hi = N3.frac (2704093286337535133326492867491580336322518875102800996920179359568742059654636028041835549966089731074136806618315380358845228023367903640395124435126433181270231133319254283) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_95256a34b528bf0f
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (2704093286337535133326492867491580336322518875102800996920179359568742059654636028041835549966089731074136806618315380358845228023367903640395124435126433181270231133319254283 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (20457279692122961796646475760373818120606913938829125560967602967103875094530065624566770397733797620412540019379537714051383987436364191766708647543488510962214688598826757877 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G000082P08AtanShifted.hi) = N3.frac (20457279692122961796646475760373818120606913938829125560967602967103875094530065624566770397733797620412540019379537714051383987436364191766708647543488510962214688598826757877) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (2704093286324124221855295042173661812625479539891811999764599102337456598496772654311999484051089307397068225195972271921537899450568378540536839390192073862753748102582972149 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (20457279692136372708191398525658077499571325338986914160028982544817165482409066428134551637078322326751967051456290998868122161352426688565872028248977574045774763392194760971 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G000082P08AtanShifted.lo) = N3.frac (20457279692136372708191398525658077499571325338986914160028982544817165482409066428134551637078322326751967051456290998868122161352426688565872028248977574045774763392194760971) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G000082P08AtanPositive.lo = N3.frac (20457279692122961796646475760373818120606913938829125560967602967103875094530065624566770397733797620412540019379537714051383987436364191766708647543488510962214688598826757877) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_77d3af278562a093
  have hBridge46 : q11EdgeS003G000082P08AtanPositive.hi = N3.frac (20457279692136372708191398525658077499571325338986914160028982544817165482409066428134551637078322326751967051456290998868122161352426688565872028248977574045774763392194760971) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8f2ce24eff38ac18
  have hInt47 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (20457279692122961796646475760373818120606913938829125560967602967103875094530065624566770397733797620412540019379537714051383987436364191766708647543488510962214688598826757877 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (20457279692122961796646475760373818120606913938829125560967602967103875094530065624566770397733797620412540019379537714051383987436364191766708647543488510962214688598826757877 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G000082P08AtanShifted.hi) = q11EdgeS003G000082P08AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (20457279692136372708191398525658077499571325338986914160028982544817165482409066428134551637078322326751967051456290998868122161352426688565872028248977574045774763392194760971 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (20457279692136372708191398525658077499571325338986914160028982544817165482409066428134551637078322326751967051456290998868122161352426688565872028248977574045774763392194760971 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G000082P08AtanShifted.lo) = q11EdgeS003G000082P08AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G000082P08AtanValue_exact : atanI q11EdgeS003G000082P08AtanArgument = q11EdgeS003G000082P08AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G000082P08AtanArgument q11EdgeS003G000082P08AtanMagnitude q11EdgeS003G000082P08AtanPositive q11EdgeS003G000082P08AtanValue
    q11EdgeS003G000082P08AtanMagnitude_exact q11EdgeS003G000082P08AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G000082P08AtanArgument = N3.frac (5721856029314330005799) (1061259268550000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1061259268550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1061259268549999999999 rfl
  have hInt7 : (0 : Int) * 1061259268550000000000 ≤ (5721856029314330005799 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5721856029314330005799 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G000082P08AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G000082P08AtanPositive.lo = N3.frac (20457279692122961796646475760373818120606913938829125560967602967103875094530065624566770397733797620412540019379537714051383987436364191766708647543488510962214688598826757877) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_77d3af278562a093
  have hBridge10 : q11EdgeS003G000082P08AtanPositive.hi = N3.frac (20457279692136372708191398525658077499571325338986914160028982544817165482409066428134551637078322326751967051456290998868122161352426688565872028248977574045774763392194760971) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8f2ce24eff38ac18
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1525468647680 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) ≤ (20457279692122961796646475760373818120606913938829125560967602967103875094530065624566770397733797620412540019379537714051383987436364191766708647543488510962214688598826757877 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 6392009646494312941640107400265000892559268979975954697048033360243276905508662970918205237817198577419930171608061123894271479761965828116730293156817731272957197164899991552 rfl
  have hInt13 : (20457279692122961796646475760373818120606913938829125560967602967103875094530065624566770397733797620412540019379537714051383987436364191766708647543488510962214688598826757877 : Int) * 1099511627776 < ((1525468647680 : Int)+1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 8352978346773858111834305589094919488600595116425030647179452607345757780396193561553484893064836698466238897044533215966747652348974924891988059369526460727042802835100008447 rfl
  have hBridge14 : (rdn q11EdgeS003G000082P08AtanPositive.lo) = N3.frac (1525468647680) 1099511627776 := root129_rdn_cert (1525468647680 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1525468647682 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (20457279692136372708191398525658077499571325338986914160028982544817165482409066428134551637078322326751967051456290998868122161352426688565872028248977574045774763392194760971 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 6392474835944122494060907526659912272620850682047054580563953598468835878826985258819530247246965707421331060962202237280912595845943549571482949800761280413317128443444330495 rfl
  have hInt17 : (20457279692136372708191398525658077499571325338986914160028982544817165482409066428134551637078322326751967051456290998868122161352426688565872028248977574045774763392194760971 : Int) * 1099511627776 ≤ (1525468647682 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 8352513157324048559413505462700008108539013414353930763663532369120198807077871273652159883635069568464838007690392102580106536264997203437235402725582911586682871556555669504 rfl
  have hBridge18 : (rup q11EdgeS003G000082P08AtanPositive.hi) = N3.frac (1525468647682) 1099511627776 := root129_rup_cert (1525468647682 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G000082P08AtanValue.lo = N3.frac (5958861905) (4294967296) := rfl
  have hBridge20 : q11EdgeS003G000082P08AtanValue.hi = N3.frac (762734323841) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1525468647680 : Int) * 4294967296 = (5958861905 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G000082P08AtanPositive.lo) = q11EdgeS003G000082P08AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1525468647682 : Int) * 549755813888 = (762734323841 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G000082P08AtanPositive.hi) = q11EdgeS003G000082P08AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G000082P08 : EV := ⟨⟨((-93480548009 : Rat) / 137438953472), ((-747844384045 : Rat) / 1099511627776)⟩, ⟨((314927457235 : Rat) / 2199023255552), ((307546345 : Rat) / 2147483648)⟩, ⟨((5958861905 : Rat) / 4294967296), ((762734323841 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS003G000082P08AtU_exact : edge q11EdgeS003G000082P08U q11EdgeS003G000082Y = q11EdgeS003G000082P08 := by
  refine q11Edge082_exact q11EdgeS003G000082P08U q11EdgeS003G000082Y q11EdgeS003G000082P08LogArgument q11EdgeS003G000082P08AtanArgument q11EdgeS003G000082P08LogValue q11EdgeS003G000082P08AtanValue q11EdgeS003G000082P08
    q11EdgeS003G000082P08LogArgument_exact q11EdgeS003G000082P08AtanArgument_exact q11EdgeS003G000082P08LogValue_exact q11EdgeS003G000082P08AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G000082P08U = N3.frac (5721856029314330005799) (5042953842797936005000) := rfl
  have hBridge5 : q11EdgeS003G000082Y = N3.frac (212251853710000000) (1008590768559587201) := rfl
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
  have hInt17 : 0 < (5042953842797936005000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5042953842797936004999 rfl
  have hInt18 : (0 : Int) * 5042953842797936005000 ≤ (5721856029314330005799 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5721856029314330005799 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G000082P08U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1008590768559587201 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1008590768559587200 rfl
  have hInt22 : (0 : Int) * 1008590768559587201 ≤ (212251853710000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 212251853710000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G000082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G000082P08LogValue.lo = N3.frac (314927457235) (1099511627776) := rfl
  have hBridge25 : q11EdgeS003G000082P08LogValue.hi = N3.frac (307546345) (1073741824) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (314927457235 : Int) * (2199023255552 : Int) = (314927457235 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G000082P08LogValue.lo) = N3.frac (314927457235) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1073741824 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2147483648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (307546345 : Int) * (2147483648 : Int) = (307546345 : Int) * 2 * 1073741824 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G000082P08LogValue.hi) = N3.frac (307546345) (2147483648) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G000082P08AtanValue.lo = N3.frac (5958861905) (4294967296) := rfl
  have hBridge37 : q11EdgeS003G000082P08AtanValue.hi = N3.frac (762734323841) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((314927457235 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1884095798317 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G000082P08LogValue.lo) - (1 : Rat)) = N3.frac (-1884095798317) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5042953842797936005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (11089572776987986062221256949760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (5721856029314330005799 : Int) * (-1884095798317 : Int) * (11089572776987986062221256949760000 : Int) = (-10780524903405922346403854144440283 : Int) * 5042953842797936005000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS003G000082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G000082P08LogValue.lo) - (1 : Rat))) = N3.frac (-10780524903405922346403854144440283) (11089572776987986062221256949760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1008590768559587201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (33842690359460406684024832 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (212251853710000000 : Int) * (5958861905 : Int) * (33842690359460406684024832 : Int) = (9881089729204311855859375 : Int) * 1008590768559587201 * 4294967296 := rfl
  have hBridge52 : (q11EdgeS003G000082Y * q11EdgeS003G000082P08AtanValue.lo) = N3.frac (9881089729204311855859375) (33842690359460406684024832) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (11089572776987986062221256949760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (33842690359460406684024832 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (11089572776987986062221256949760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-10780524903405922346403854144440283 : Int) * 33842690359460406684024832 + (9881089729204311855859375 : Int) * 11089572776987986062221256949760000) * (11089572776987986062221256949760000 : Int) = (-7542689420940253437475854144440283 : Int) * 11089572776987986062221256949760000 * 33842690359460406684024832 := rfl
  have hBridge57 : ((q11EdgeS003G000082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G000082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS003G000082Y * q11EdgeS003G000082P08AtanValue.lo)) = N3.frac (-7542689420940253437475854144440283) (11089572776987986062221256949760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2147483648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2147483648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((307546345 : Int) * 1 - (1 : Int) * 2147483648) * (2147483648 : Int) = (-1839937303 : Int) * 2147483648 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G000082P08LogValue.hi) - (1 : Rat)) = N3.frac (-1839937303) (2147483648) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5042953842797936005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2147483648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (10829660915027330138887946240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (5721856029314330005799 : Int) * (-1839937303 : Int) * (10829660915027330138887946240000 : Int) = (-10527856350730897290121786420097 : Int) * 5042953842797936005000 * 2147483648 := rfl
  have hBridge67 : (q11EdgeS003G000082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G000082P08LogValue.hi) - (1 : Rat))) = N3.frac (-10527856350730897290121786420097) (10829660915027330138887946240000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1008590768559587201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4331864366010932055555178496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (212251853710000000 : Int) * (762734323841 : Int) * (4331864366010932055555178496 : Int) = (1264779485339810135157109375 : Int) * 1008590768559587201 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS003G000082Y * q11EdgeS003G000082P08AtanValue.hi) = N3.frac (1264779485339810135157109375) (4331864366010932055555178496) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (10829660915027330138887946240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4331864366010932055555178496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (10829660915027330138887946240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-10527856350730897290121786420097 : Int) * 4331864366010932055555178496 + (1264779485339810135157109375 : Int) * 10829660915027330138887946240000) * (10829660915027330138887946240000 : Int) = (-7365907637381371952229012982597 : Int) * 10829660915027330138887946240000 * 4331864366010932055555178496 := rfl
  have hBridge77 : ((q11EdgeS003G000082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G000082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS003G000082Y * q11EdgeS003G000082P08AtanValue.hi)) = N3.frac (-7365907637381371952229012982597) (10829660915027330138887946240000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (11089572776987986062221256949760000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-747844384072 : Int) * 11089572776987986062221256949760000 ≤ (-7542689420940253437475854144440283 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1366134564520740729425266466619392 rfl
  have hInt80 : (-7542689420940253437475854144440283 : Int) * 1099511627776 < ((-747844384072 : Int)+1) * 11089572776987986062221256949760000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9723438212467245332795990483140607 rfl
  have hBridge81 : (rdn ((q11EdgeS003G000082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G000082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS003G000082Y * q11EdgeS003G000082P08AtanValue.lo))) = N3.frac (-747844384072) 1099511627776 := root129_rdn_cert (-747844384072 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (10829660915027330138887946240000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-747844384045 : Int)-1) * 10829660915027330138887946240000 < (-7365907637381371952229012982597 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 791831677114811237697457225727 rfl
  have hInt84 : (-7365907637381371952229012982597 : Int) * 1099511627776 ≤ (-747844384045 : Int) * 10829660915027330138887946240000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10037829237912518901190489014272 rfl
  have hBridge85 : (rup ((q11EdgeS003G000082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G000082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS003G000082Y * q11EdgeS003G000082P08AtanValue.hi))) = N3.frac (-747844384045) 1099511627776 := root129_rup_cert (-747844384045 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G000082P08.g.lo = N3.frac (-93480548009) (137438953472) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-747844384072 : Int) * 137438953472 = (-93480548009 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G000082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G000082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS003G000082Y * q11EdgeS003G000082P08AtanValue.lo))) = q11EdgeS003G000082P08.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G000082P08.g.hi = N3.frac (-747844384045) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-747844384045 : Int) * 1099511627776 = (-747844384045 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G000082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G000082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS003G000082Y * q11EdgeS003G000082P08AtanValue.hi))) = q11EdgeS003G000082P08.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G000082P08.l.lo = N3.frac (314927457235) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (314927457235 : Int) * 2199023255552 = (314927457235 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G000082P08LogValue.lo) = q11EdgeS003G000082P08.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G000082P08.l.hi = N3.frac (307546345) (2147483648) := rfl
  have hInt102 : (2147483648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2147483648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (307546345 : Int) * 2147483648 = (307546345 : Int) * 2147483648 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G000082P08LogValue.hi) = q11EdgeS003G000082P08.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G000082P08.a.lo = N3.frac (5958861905) (4294967296) := rfl
  have hInt107 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (5958861905 : Int) * 4294967296 = (5958861905 : Int) * 4294967296 := rfl
  have hBridge110 : q11EdgeS003G000082P08AtanValue.lo = q11EdgeS003G000082P08.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G000082P08.a.hi = N3.frac (762734323841) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (762734323841 : Int) * 549755813888 = (762734323841 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS003G000082P08AtanValue.hi = q11EdgeS003G000082P08.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G000082P08_exact : edge (q11EdgeS003G000082X - pinnedEdge 8) q11EdgeS003G000082Y = q11EdgeS003G000082P08 := by
  rw [q11EdgeS003G000082P08U_exact]
  exact q11EdgeS003G000082P08AtU_exact

end Li2Lean.P0.Q11Data
end
