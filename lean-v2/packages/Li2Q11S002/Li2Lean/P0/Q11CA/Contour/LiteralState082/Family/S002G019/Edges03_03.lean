/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S002G019.Coordinates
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
def q11EdgeS002G019082P03U : Rat := ((555271124732390319399 : Rat) / 314327109478340661250)
def q11EdgeS002G019082P03LogArgument : Rat := ((311320254716375725024300611401369235721201 : Rat) / 98801531753008755564531440705087251562500)
def q11EdgeS002G019082P03AtanArgument : Rat := ((555271124732390319399 : Rat) / 54719582918750000000)
theorem q11EdgeS002G019082P03U_exact : q11EdgeS002G019082X - pinnedEdge 3 = q11EdgeS002G019082P03U := by
  have hBridge1 : q11EdgeS002G019082X = N3.frac (3006902272625412930721) (1257308437913362645000) := rfl
  have hBridge2 : pinnedEdge 3 = N3.frac (20) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1257308437913362645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (314327109478340661250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3006902272625412930721 : Int) * 32 - (20 : Int) * 1257308437913362645000) * (314327109478340661250 : Int) = (555271124732390319399 : Int) * 1257308437913362645000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G019082X - pinnedEdge 3) = N3.frac (555271124732390319399) (314327109478340661250) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G019082P03U = N3.frac (555271124732390319399) (314327109478340661250) := rfl
  have hInt9 : (314327109478340661250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (314327109478340661250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (555271124732390319399 : Int) * 314327109478340661250 = (555271124732390319399 : Int) * 314327109478340661250 := rfl
  have hBridge12 : (q11EdgeS002G019082X - pinnedEdge 3) = q11EdgeS002G019082P03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G019082P03LogArgument_exact : q11EdgeS002G019082P03U ^ 2 + q11EdgeS002G019082Y ^ 2 = q11EdgeS002G019082P03LogArgument := by
  have hBridge1 : q11EdgeS002G019082P03U = N3.frac (555271124732390319399) (314327109478340661250) := rfl
  have hInt2 : (314327109478340661250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (314327109478340661250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (98801531753008755564531440705087251562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (555271124732390319399 : Int) * (555271124732390319399 : Int) * (98801531753008755564531440705087251562500 : Int) = (308326021961573768255199048901369235721201 : Int) * 314327109478340661250 * 314327109478340661250 := rfl
  have hBridge6 : (q11EdgeS002G019082P03U * q11EdgeS002G019082P03U) = N3.frac (308326021961573768255199048901369235721201) (98801531753008755564531440705087251562500) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G019082P03U ^ 2) = (q11EdgeS002G019082P03U * q11EdgeS002G019082P03U) := pow_two q11EdgeS002G019082P03U
  have hBridge8 : (q11EdgeS002G019082P03U ^ 2) = N3.frac (308326021961573768255199048901369235721201) (98801531753008755564531440705087251562500) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G019082Y = N3.frac (43775666335000000) (251461687582672529) := rfl
  have hInt10 : (251461687582672529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (251461687582672529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (63232980321925603561300122051255841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (43775666335000000 : Int) * (43775666335000000 : Int) * (63232980321925603561300122051255841 : Int) = (1916308963073252332225000000000000 : Int) * 251461687582672529 * 251461687582672529 := rfl
  have hBridge14 : (q11EdgeS002G019082Y * q11EdgeS002G019082Y) = N3.frac (1916308963073252332225000000000000) (63232980321925603561300122051255841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G019082Y ^ 2) = (q11EdgeS002G019082Y * q11EdgeS002G019082Y) := pow_two q11EdgeS002G019082Y
  have hBridge16 : (q11EdgeS002G019082Y ^ 2) = N3.frac (1916308963073252332225000000000000) (63232980321925603561300122051255841) := hBridge15.trans hBridge14
  have hInt17 : (98801531753008755564531440705087251562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (63232980321925603561300122051255841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (98801531753008755564531440705087251562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((308326021961573768255199048901369235721201 : Int) * 63232980321925603561300122051255841 + (1916308963073252332225000000000000 : Int) * 98801531753008755564531440705087251562500) * (98801531753008755564531440705087251562500 : Int) = (311320254716375725024300611401369235721201 : Int) * 98801531753008755564531440705087251562500 * 63232980321925603561300122051255841 := rfl
  have hBridge21 : ((q11EdgeS002G019082P03U ^ 2) + (q11EdgeS002G019082Y ^ 2)) = N3.frac (311320254716375725024300611401369235721201) (98801531753008755564531440705087251562500) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G019082P03LogArgument = N3.frac (311320254716375725024300611401369235721201) (98801531753008755564531440705087251562500) := rfl
  have hInt23 : (98801531753008755564531440705087251562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (98801531753008755564531440705087251562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (311320254716375725024300611401369235721201 : Int) * 98801531753008755564531440705087251562500 = (311320254716375725024300611401369235721201 : Int) * 98801531753008755564531440705087251562500 := rfl
  have hBridge26 : ((q11EdgeS002G019082P03U ^ 2) + (q11EdgeS002G019082Y ^ 2)) = q11EdgeS002G019082P03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G019082P03AtanArgument_exact : q11EdgeS002G019082P03U / q11EdgeS002G019082Y = q11EdgeS002G019082P03AtanArgument := by
  have hBridge1 : q11EdgeS002G019082P03U = N3.frac (555271124732390319399) (314327109478340661250) := rfl
  have hBridge2 : q11EdgeS002G019082Y = N3.frac (43775666335000000) (251461687582672529) := rfl
  have hInt3 : (314327109478340661250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (251461687582672529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (54719582918750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (43775666335000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (555271124732390319399 : Int) * 251461687582672529 * (54719582918750000000 : Int) = (555271124732390319399 : Int) * 314327109478340661250 * (43775666335000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G019082P03U / q11EdgeS002G019082Y) = N3.frac (555271124732390319399) (54719582918750000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G019082P03AtanArgument = N3.frac (555271124732390319399) (54719582918750000000) := rfl
  have hInt10 : (54719582918750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (54719582918750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (555271124732390319399 : Int) * 54719582918750000000 = (555271124732390319399 : Int) * 54719582918750000000 := rfl
  have hBridge13 : (q11EdgeS002G019082P03U / q11EdgeS002G019082Y) = q11EdgeS002G019082P03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G019082P03LogK : Int := 2
def q11EdgeS002G019082P03LogDown : Rat := ((866130903917 : Rat) / 1099511627776)
def q11EdgeS002G019082P03LogUp : Rat := ((433065451959 : Rat) / 549755813888)
def q11EdgeS002G019082P03LogY : Rat := ((-233380723859 : Rat) / 1965642531693)
theorem q11EdgeS002G019082P03LogK_exact : logRed q11EdgeS002G019082P03LogArgument = q11EdgeS002G019082P03LogK := by
  have hBridge1 : q11EdgeS002G019082P03LogArgument = N3.frac (311320254716375725024300611401369235721201) (98801531753008755564531440705087251562500) := rfl
  have hInt2 : (98801531753008755564531440705087251562500 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (3148640597408966111089036944042389156301 : Int) * 311320254716375725024300611401369235721201 + (-9921259067583535909752495637287714593855 : Int) * 98801531753008755564531440705087251562500 = 1 := rfl
  have hBridge4 : q11EdgeS002G019082P03LogArgument.num = (311320254716375725024300611401369235721201 : Int) ∧ q11EdgeS002G019082P03LogArgument.den = (98801531753008755564531440705087251562500 : Nat) := N3.canonical hInt2 (3148640597408966111089036944042389156301) (-9921259067583535909752495637287714593855) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 137 ≤ 311320254716375725024300611401369235721201 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (311320254716375725024300611401369235721201 : Nat) < 2 ^ (137 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 311320254716375725024300611401369235721201 = 137 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 136 ≤ 98801531753008755564531440705087251562500 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (98801531753008755564531440705087251562500 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 98801531753008755564531440705087251562500 = 136 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (98801531753008755564531440705087251562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (197603063506017511129062881410174503125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (311320254716375725024300611401369235721201 : Int) * 1 * (197603063506017511129062881410174503125000 : Int) = (311320254716375725024300611401369235721201 : Int) * 98801531753008755564531440705087251562500 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS002G019082P03LogArgument / pow2z (1 : Int)) = N3.frac (311320254716375725024300611401369235721201) (197603063506017511129062881410174503125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (197603063506017511129062881410174503125000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 197603063506017511129062881410174503124999 rfl
  have hInt41 : (4 : Int) * 197603063506017511129062881410174503125000 < (311320254716375725024300611401369235721201 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 143548510125057130556650308563409694663602 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS002G019082P03LogArgument / pow2z (1 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (137 : Int) - 136 = 1 := rfl
  have he : (Nat.log2 q11EdgeS002G019082P03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G019082P03LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 311320254716375725024300611401369235721201 : Int) - (Nat.log2 98801531753008755564531440705087251562500 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS002G019082P03LogArgument (1) he hBridge42
theorem q11EdgeS002G019082P03LogDown_exact : rdn (q11EdgeS002G019082P03LogArgument / pow2z q11EdgeS002G019082P03LogK) = q11EdgeS002G019082P03LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G019082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G019082P03LogK]
  have hBridge8 : pow2z q11EdgeS002G019082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G019082P03LogArgument = N3.frac (311320254716375725024300611401369235721201) (98801531753008755564531440705087251562500) := rfl
  have hInt10 : (98801531753008755564531440705087251562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (395206127012035022258125762820349006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (311320254716375725024300611401369235721201 : Int) * 1 * (395206127012035022258125762820349006250000 : Int) = (311320254716375725024300611401369235721201 : Int) * 98801531753008755564531440705087251562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G019082P03LogArgument / pow2z q11EdgeS002G019082P03LogK) = N3.frac (311320254716375725024300611401369235721201) (395206127012035022258125762820349006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (395206127012035022258125762820349006250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (866130903917 : Int) * 395206127012035022258125762820349006250000 ≤ (311320254716375725024300611401369235721201 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 370610458589260948017476778301574342428976 rfl
  have hInt18 : (311320254716375725024300611401369235721201 : Int) * 1099511627776 < ((866130903917 : Int)+1) * 395206127012035022258125762820349006250000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24595668422774074240648984518774663821023 rfl
  have hBridge19 : (rdn (q11EdgeS002G019082P03LogArgument / pow2z q11EdgeS002G019082P03LogK)) = N3.frac (866130903917) 1099511627776 := root129_rdn_cert (866130903917 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G019082P03LogDown = N3.frac (866130903917) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (866130903917 : Int) * 1099511627776 = (866130903917 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G019082P03LogArgument / pow2z q11EdgeS002G019082P03LogK)) = q11EdgeS002G019082P03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G019082P03LogUp_exact : rup (q11EdgeS002G019082P03LogArgument / pow2z q11EdgeS002G019082P03LogK) = q11EdgeS002G019082P03LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G019082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G019082P03LogK]
  have hBridge8 : pow2z q11EdgeS002G019082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G019082P03LogArgument = N3.frac (311320254716375725024300611401369235721201) (98801531753008755564531440705087251562500) := rfl
  have hInt10 : (98801531753008755564531440705087251562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (395206127012035022258125762820349006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (311320254716375725024300611401369235721201 : Int) * 1 * (395206127012035022258125762820349006250000 : Int) = (311320254716375725024300611401369235721201 : Int) * 98801531753008755564531440705087251562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G019082P03LogArgument / pow2z q11EdgeS002G019082P03LogK) = N3.frac (311320254716375725024300611401369235721201) (395206127012035022258125762820349006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (395206127012035022258125762820349006250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((866130903918 : Int)-1) * 395206127012035022258125762820349006250000 < (311320254716375725024300611401369235721201 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 370610458589260948017476778301574342428975 rfl
  have hInt18 : (311320254716375725024300611401369235721201 : Int) * 1099511627776 ≤ (866130903918 : Int) * 395206127012035022258125762820349006250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24595668422774074240648984518774663821024 rfl
  have hBridge19 : (rup (q11EdgeS002G019082P03LogArgument / pow2z q11EdgeS002G019082P03LogK)) = N3.frac (866130903918) 1099511627776 := root129_rup_cert (866130903918 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G019082P03LogUp = N3.frac (433065451959) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (866130903918 : Int) * 549755813888 = (433065451959 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G019082P03LogArgument / pow2z q11EdgeS002G019082P03LogK)) = q11EdgeS002G019082P03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G019082P03LogY_exact : logCoordinate q11EdgeS002G019082P03LogDown = q11EdgeS002G019082P03LogY := by
  have hBridge1 : q11EdgeS002G019082P03LogDown = N3.frac (866130903917) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((866130903917 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-233380723859 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS002G019082P03LogDown - (1 : Rat)) = N3.frac (-233380723859) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((866130903917 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1965642531693 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS002G019082P03LogDown + (1 : Rat)) = N3.frac (1965642531693) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1965642531693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1965642531693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-233380723859 : Int) * 1099511627776 * (1965642531693 : Int) = (-233380723859 : Int) * 1099511627776 * (1965642531693 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G019082P03LogDown - (1 : Rat)) / (q11EdgeS002G019082P03LogDown + (1 : Rat))) = N3.frac (-233380723859) (1965642531693) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G019082P03LogDown = ((q11EdgeS002G019082P03LogDown - (1 : Rat)) / (q11EdgeS002G019082P03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G019082P03LogDown = N3.frac (-233380723859) (1965642531693) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G019082P03LogY = N3.frac (-233380723859) (1965642531693) := rfl
  have hInt23 : (1965642531693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1965642531693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-233380723859 : Int) * 1965642531693 = (-233380723859 : Int) * 1965642531693 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G019082P03LogDown = q11EdgeS002G019082P03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G019082P03LogH0 : Rat := ((111029447436790825871332416073358532181997032313710400571336381212271317166391969505456509775977358945407453575766679963260196 : Rat) / 110505751209631959653068622165025346954659773826381157767388668006157987860985058677924323295357129561762856592478310410301955)
def q11EdgeS002G019082P03LogH1 : Rat := ((9615004240085926883606234156140541179265123214860360948843061689313146052466721303357481297421613561 : Rat) / 28600643189807023548465023979486016323616584638396166363171544360532609992897618237620273854676966795)
def q11EdgeS002G019082P03LogH2 : Rat := ((1495532428649116986954874332863297629632321035495679081931888480162647485216 : Rat) / 7402300621611051623745230510512617346240226467085468551110383130506477951955)
def q11EdgeS002G019082P03LogH3 : Rat := ((55345164809488166952370682260792402476940422490765 : Rat) / 383166589150214645314785892550313091748414584363359)
def q11EdgeS002G019082P03LogH4 : Rat := ((1592276120252803292984284 : Rat) / 14167085395468377201302913)
def q11EdgeS002G019082P03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G019082P03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G019082P03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G019082P03LogP1 : Rat := ((54466562268950811851881 : Rat) / 3863750562400466509446249)
def q11EdgeS002G019082P03LogP2 : Rat := ((2966606405397496209696161802029893376683238161 : Rat) / 14928568408449921246030619190271938639548620170001)
def q11EdgeS002G019082P03LogP3 : Rat := ((161580852507051063126828012155926162309844227634385475129392178830841 : Rat) / 57680264583982220444768029952046368931742024418847806891769219198751776249)
def q11EdgeS002G019082P03LogP4 : Rat := ((8800753564545453628453716648359262421270767467543143193643492634683378210955457456646661921 : Rat) / 222862154725769014663363823216774153171038321857632465167570475536617740204397025228209926140340001)
def q11EdgeS002G019082P03LogP5 : Rat := ((479346792037005767965134669012357315943620414742054988114168497921193325611287949983718005181248719721382934923401 : Rat) / 861083775659469815478456796091106599646699536309463567018612997450581723592091366321488233470315295286463817603727094106249)
def q11EdgeS002G019082P03LogP6 : Rat := ((26108371896905389832178089141288338089993745941749755501928968961249070819636136216188132037438789039004049484332360811542337813692767281 : Rat) / 3327012922478193634156068568389527031112220507567063888650200273085382994185421069745450447798371677152302450389635103344512988369227624132560510001)
theorem q11EdgeS002G019082P03LogH6_exact : hsum (q11EdgeS002G019082P03LogY ^ 2) 6 0 = q11EdgeS002G019082P03LogH6 := by
  have hBridge1 : q11EdgeS002G019082P03LogY = N3.frac (-233380723859) (1965642531693) := rfl
  have hInt2 : (1965642531693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1965642531693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3863750562400466509446249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-233380723859 : Int) * (-233380723859 : Int) * (3863750562400466509446249 : Int) = (54466562268950811851881 : Int) * 1965642531693 * 1965642531693 := rfl
  have hBridge6 : (q11EdgeS002G019082P03LogY * q11EdgeS002G019082P03LogY) = N3.frac (54466562268950811851881) (3863750562400466509446249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G019082P03LogY ^ 2) = (q11EdgeS002G019082P03LogY * q11EdgeS002G019082P03LogY) := pow_two q11EdgeS002G019082P03LogY
  have hBridge8 : (q11EdgeS002G019082P03LogY ^ 2) = N3.frac (54466562268950811851881) (3863750562400466509446249) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G019082P03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G019082P03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G019082P03LogH5_exact : hsum (q11EdgeS002G019082P03LogY ^ 2) 5 1 = q11EdgeS002G019082P03LogH5 := by
  have hBridge1 : q11EdgeS002G019082P03LogY = N3.frac (-233380723859) (1965642531693) := rfl
  have hInt2 : (1965642531693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1965642531693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3863750562400466509446249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-233380723859 : Int) * (-233380723859 : Int) * (3863750562400466509446249 : Int) = (54466562268950811851881 : Int) * 1965642531693 * 1965642531693 := rfl
  have hBridge6 : (q11EdgeS002G019082P03LogY * q11EdgeS002G019082P03LogY) = N3.frac (54466562268950811851881) (3863750562400466509446249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G019082P03LogY ^ 2) = (q11EdgeS002G019082P03LogY * q11EdgeS002G019082P03LogY) := pow_two q11EdgeS002G019082P03LogY
  have hBridge8 : (q11EdgeS002G019082P03LogY ^ 2) = N3.frac (54466562268950811851881) (3863750562400466509446249) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G019082P03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G019082P03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3863750562400466509446249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (54466562268950811851881 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3863750562400466509446249 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G019082P03LogY ^ 2) * q11EdgeS002G019082P03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G019082P03LogY ^ 2) * q11EdgeS002G019082P03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G019082P03LogY ^ 2) * q11EdgeS002G019082P03LogH6)) = q11EdgeS002G019082P03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G019082P03LogY ^ 2) 5 0 q11EdgeS002G019082P03LogH6 q11EdgeS002G019082P03LogH5 q11EdgeS002G019082P03LogH6_exact hBridge32
theorem q11EdgeS002G019082P03LogH4_exact : hsum (q11EdgeS002G019082P03LogY ^ 2) 4 2 = q11EdgeS002G019082P03LogH4 := by
  have hBridge1 : q11EdgeS002G019082P03LogY = N3.frac (-233380723859) (1965642531693) := rfl
  have hInt2 : (1965642531693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1965642531693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3863750562400466509446249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-233380723859 : Int) * (-233380723859 : Int) * (3863750562400466509446249 : Int) = (54466562268950811851881 : Int) * 1965642531693 * 1965642531693 := rfl
  have hBridge6 : (q11EdgeS002G019082P03LogY * q11EdgeS002G019082P03LogY) = N3.frac (54466562268950811851881) (3863750562400466509446249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G019082P03LogY ^ 2) = (q11EdgeS002G019082P03LogY * q11EdgeS002G019082P03LogY) := pow_two q11EdgeS002G019082P03LogY
  have hBridge8 : (q11EdgeS002G019082P03LogY ^ 2) = N3.frac (54466562268950811851881) (3863750562400466509446249) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G019082P03LogH4 = N3.frac (1592276120252803292984284) (14167085395468377201302913) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G019082P03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3863750562400466509446249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (42501256186405131603908739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (54466562268950811851881 : Int) * (1 : Int) * (42501256186405131603908739 : Int) = (54466562268950811851881 : Int) * 3863750562400466509446249 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G019082P03LogY ^ 2) * q11EdgeS002G019082P03LogH5) = N3.frac (54466562268950811851881) (42501256186405131603908739) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (42501256186405131603908739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (14167085395468377201302913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 42501256186405131603908739 + (54466562268950811851881 : Int) * 9) * (14167085395468377201302913 : Int) = (1592276120252803292984284 : Int) * 9 * 42501256186405131603908739 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G019082P03LogY ^ 2) * q11EdgeS002G019082P03LogH5)) = N3.frac (1592276120252803292984284) (14167085395468377201302913) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (14167085395468377201302913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (14167085395468377201302913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1592276120252803292984284 : Int) * 14167085395468377201302913 = (1592276120252803292984284 : Int) * 14167085395468377201302913 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G019082P03LogY ^ 2) * q11EdgeS002G019082P03LogH5)) = q11EdgeS002G019082P03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G019082P03LogY ^ 2) 4 1 q11EdgeS002G019082P03LogH5 q11EdgeS002G019082P03LogH4 q11EdgeS002G019082P03LogH5_exact hBridge32
theorem q11EdgeS002G019082P03LogH3_exact : hsum (q11EdgeS002G019082P03LogY ^ 2) 3 3 = q11EdgeS002G019082P03LogH3 := by
  have hBridge1 : q11EdgeS002G019082P03LogY = N3.frac (-233380723859) (1965642531693) := rfl
  have hInt2 : (1965642531693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1965642531693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3863750562400466509446249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-233380723859 : Int) * (-233380723859 : Int) * (3863750562400466509446249 : Int) = (54466562268950811851881 : Int) * 1965642531693 * 1965642531693 := rfl
  have hBridge6 : (q11EdgeS002G019082P03LogY * q11EdgeS002G019082P03LogY) = N3.frac (54466562268950811851881) (3863750562400466509446249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G019082P03LogY ^ 2) = (q11EdgeS002G019082P03LogY * q11EdgeS002G019082P03LogY) := pow_two q11EdgeS002G019082P03LogY
  have hBridge8 : (q11EdgeS002G019082P03LogY ^ 2) = N3.frac (54466562268950811851881) (3863750562400466509446249) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G019082P03LogH3 = N3.frac (55345164809488166952370682260792402476940422490765) (383166589150214645314785892550313091748414584363359) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G019082P03LogH4 = N3.frac (1592276120252803292984284) (14167085395468377201302913) := rfl
  have hInt19 : (3863750562400466509446249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (14167085395468377201302913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (54738084164316377902112270364330441678344940623337 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (54466562268950811851881 : Int) * (1592276120252803292984284 : Int) * (54738084164316377902112270364330441678344940623337 : Int) = (86725806453112721465487413780280114085068838204 : Int) * 3863750562400466509446249 * 14167085395468377201302913 := rfl
  have hBridge23 : ((q11EdgeS002G019082P03LogY ^ 2) * q11EdgeS002G019082P03LogH4) = N3.frac (86725806453112721465487413780280114085068838204) (54738084164316377902112270364330441678344940623337) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (54738084164316377902112270364330441678344940623337 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (383166589150214645314785892550313091748414584363359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 54738084164316377902112270364330441678344940623337 + (86725806453112721465487413780280114085068838204 : Int) * 7) * (383166589150214645314785892550313091748414584363359 : Int) = (55345164809488166952370682260792402476940422490765 : Int) * 7 * 54738084164316377902112270364330441678344940623337 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G019082P03LogY ^ 2) * q11EdgeS002G019082P03LogH4)) = N3.frac (55345164809488166952370682260792402476940422490765) (383166589150214645314785892550313091748414584363359) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (383166589150214645314785892550313091748414584363359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (383166589150214645314785892550313091748414584363359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (55345164809488166952370682260792402476940422490765 : Int) * 383166589150214645314785892550313091748414584363359 = (55345164809488166952370682260792402476940422490765 : Int) * 383166589150214645314785892550313091748414584363359 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G019082P03LogY ^ 2) * q11EdgeS002G019082P03LogH4)) = q11EdgeS002G019082P03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G019082P03LogY ^ 2) 3 2 q11EdgeS002G019082P03LogH4 q11EdgeS002G019082P03LogH3 q11EdgeS002G019082P03LogH4_exact hBridge32
theorem q11EdgeS002G019082P03LogH2_exact : hsum (q11EdgeS002G019082P03LogY ^ 2) 2 4 = q11EdgeS002G019082P03LogH2 := by
  have hBridge1 : q11EdgeS002G019082P03LogY = N3.frac (-233380723859) (1965642531693) := rfl
  have hInt2 : (1965642531693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1965642531693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3863750562400466509446249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-233380723859 : Int) * (-233380723859 : Int) * (3863750562400466509446249 : Int) = (54466562268950811851881 : Int) * 1965642531693 * 1965642531693 := rfl
  have hBridge6 : (q11EdgeS002G019082P03LogY * q11EdgeS002G019082P03LogY) = N3.frac (54466562268950811851881) (3863750562400466509446249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G019082P03LogY ^ 2) = (q11EdgeS002G019082P03LogY * q11EdgeS002G019082P03LogY) := pow_two q11EdgeS002G019082P03LogY
  have hBridge8 : (q11EdgeS002G019082P03LogY ^ 2) = N3.frac (54466562268950811851881) (3863750562400466509446249) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G019082P03LogH2 = N3.frac (1495532428649116986954874332863297629632321035495679081931888480162647485216) (7402300621611051623745230510512617346240226467085468551110383130506477951955) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G019082P03LogH3 = N3.frac (55345164809488166952370682260792402476940422490765) (383166589150214645314785892550313091748414584363359) := rfl
  have hInt19 : (3863750562400466509446249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (383166589150214645314785892550313091748414584363359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1480460124322210324749046102102523469248045293417093710222076626101295590391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (54466562268950811851881 : Int) * (55345164809488166952370682260792402476940422490765 : Int) * (1480460124322210324749046102102523469248045293417093710222076626101295590391 : Int) = (3014460865381332441165646152154832076855148415717074341962370812270378965 : Int) * 3863750562400466509446249 * 383166589150214645314785892550313091748414584363359 := rfl
  have hBridge23 : ((q11EdgeS002G019082P03LogY ^ 2) * q11EdgeS002G019082P03LogH3) = N3.frac (3014460865381332441165646152154832076855148415717074341962370812270378965) (1480460124322210324749046102102523469248045293417093710222076626101295590391) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1480460124322210324749046102102523469248045293417093710222076626101295590391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (7402300621611051623745230510512617346240226467085468551110383130506477951955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1480460124322210324749046102102523469248045293417093710222076626101295590391 + (3014460865381332441165646152154832076855148415717074341962370812270378965 : Int) * 5) * (7402300621611051623745230510512617346240226467085468551110383130506477951955 : Int) = (1495532428649116986954874332863297629632321035495679081931888480162647485216 : Int) * 5 * 1480460124322210324749046102102523469248045293417093710222076626101295590391 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G019082P03LogY ^ 2) * q11EdgeS002G019082P03LogH3)) = N3.frac (1495532428649116986954874332863297629632321035495679081931888480162647485216) (7402300621611051623745230510512617346240226467085468551110383130506477951955) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (7402300621611051623745230510512617346240226467085468551110383130506477951955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7402300621611051623745230510512617346240226467085468551110383130506477951955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1495532428649116986954874332863297629632321035495679081931888480162647485216 : Int) * 7402300621611051623745230510512617346240226467085468551110383130506477951955 = (1495532428649116986954874332863297629632321035495679081931888480162647485216 : Int) * 7402300621611051623745230510512617346240226467085468551110383130506477951955 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G019082P03LogY ^ 2) * q11EdgeS002G019082P03LogH3)) = q11EdgeS002G019082P03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G019082P03LogY ^ 2) 2 3 q11EdgeS002G019082P03LogH3 q11EdgeS002G019082P03LogH2 q11EdgeS002G019082P03LogH3_exact hBridge32
theorem q11EdgeS002G019082P03LogH1_exact : hsum (q11EdgeS002G019082P03LogY ^ 2) 1 5 = q11EdgeS002G019082P03LogH1 := by
  have hBridge1 : q11EdgeS002G019082P03LogY = N3.frac (-233380723859) (1965642531693) := rfl
  have hInt2 : (1965642531693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1965642531693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3863750562400466509446249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-233380723859 : Int) * (-233380723859 : Int) * (3863750562400466509446249 : Int) = (54466562268950811851881 : Int) * 1965642531693 * 1965642531693 := rfl
  have hBridge6 : (q11EdgeS002G019082P03LogY * q11EdgeS002G019082P03LogY) = N3.frac (54466562268950811851881) (3863750562400466509446249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G019082P03LogY ^ 2) = (q11EdgeS002G019082P03LogY * q11EdgeS002G019082P03LogY) := pow_two q11EdgeS002G019082P03LogY
  have hBridge8 : (q11EdgeS002G019082P03LogY ^ 2) = N3.frac (54466562268950811851881) (3863750562400466509446249) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G019082P03LogH1 = N3.frac (9615004240085926883606234156140541179265123214860360948843061689313146052466721303357481297421613561) (28600643189807023548465023979486016323616584638396166363171544360532609992897618237620273854676966795) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G019082P03LogH2 = N3.frac (1495532428649116986954874332863297629632321035495679081931888480162647485216) (7402300621611051623745230510512617346240226467085468551110383130506477951955) := rfl
  have hInt19 : (3863750562400466509446249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (7402300621611051623745230510512617346240226467085468551110383130506477951955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (28600643189807023548465023979486016323616584638396166363171544360532609992897618237620273854676966795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (54466562268950811851881 : Int) * (1495532428649116986954874332863297629632321035495679081931888480162647485216 : Int) * (28600643189807023548465023979486016323616584638396166363171544360532609992897618237620273854676966795 : Int) = (81456510150252367451226162978535738059595002061638827785880235802276054834181890817390012529291296 : Int) * 3863750562400466509446249 * 7402300621611051623745230510512617346240226467085468551110383130506477951955 := rfl
  have hBridge23 : ((q11EdgeS002G019082P03LogY ^ 2) * q11EdgeS002G019082P03LogH2) = N3.frac (81456510150252367451226162978535738059595002061638827785880235802276054834181890817390012529291296) (28600643189807023548465023979486016323616584638396166363171544360532609992897618237620273854676966795) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (28600643189807023548465023979486016323616584638396166363171544360532609992897618237620273854676966795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (28600643189807023548465023979486016323616584638396166363171544360532609992897618237620273854676966795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 28600643189807023548465023979486016323616584638396166363171544360532609992897618237620273854676966795 + (81456510150252367451226162978535738059595002061638827785880235802276054834181890817390012529291296 : Int) * 3) * (28600643189807023548465023979486016323616584638396166363171544360532609992897618237620273854676966795 : Int) = (9615004240085926883606234156140541179265123214860360948843061689313146052466721303357481297421613561 : Int) * 3 * 28600643189807023548465023979486016323616584638396166363171544360532609992897618237620273854676966795 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G019082P03LogY ^ 2) * q11EdgeS002G019082P03LogH2)) = N3.frac (9615004240085926883606234156140541179265123214860360948843061689313146052466721303357481297421613561) (28600643189807023548465023979486016323616584638396166363171544360532609992897618237620273854676966795) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (28600643189807023548465023979486016323616584638396166363171544360532609992897618237620273854676966795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (28600643189807023548465023979486016323616584638396166363171544360532609992897618237620273854676966795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (9615004240085926883606234156140541179265123214860360948843061689313146052466721303357481297421613561 : Int) * 28600643189807023548465023979486016323616584638396166363171544360532609992897618237620273854676966795 = (9615004240085926883606234156140541179265123214860360948843061689313146052466721303357481297421613561 : Int) * 28600643189807023548465023979486016323616584638396166363171544360532609992897618237620273854676966795 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G019082P03LogY ^ 2) * q11EdgeS002G019082P03LogH2)) = q11EdgeS002G019082P03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G019082P03LogY ^ 2) 1 4 q11EdgeS002G019082P03LogH2 q11EdgeS002G019082P03LogH1 q11EdgeS002G019082P03LogH2_exact hBridge32
theorem q11EdgeS002G019082P03LogH0_exact : hsum (q11EdgeS002G019082P03LogY ^ 2) 0 6 = q11EdgeS002G019082P03LogH0 := by
  have hBridge1 : q11EdgeS002G019082P03LogY = N3.frac (-233380723859) (1965642531693) := rfl
  have hInt2 : (1965642531693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1965642531693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3863750562400466509446249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-233380723859 : Int) * (-233380723859 : Int) * (3863750562400466509446249 : Int) = (54466562268950811851881 : Int) * 1965642531693 * 1965642531693 := rfl
  have hBridge6 : (q11EdgeS002G019082P03LogY * q11EdgeS002G019082P03LogY) = N3.frac (54466562268950811851881) (3863750562400466509446249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G019082P03LogY ^ 2) = (q11EdgeS002G019082P03LogY * q11EdgeS002G019082P03LogY) := pow_two q11EdgeS002G019082P03LogY
  have hBridge8 : (q11EdgeS002G019082P03LogY ^ 2) = N3.frac (54466562268950811851881) (3863750562400466509446249) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G019082P03LogH0 = N3.frac (111029447436790825871332416073358532181997032313710400571336381212271317166391969505456509775977358945407453575766679963260196) (110505751209631959653068622165025346954659773826381157767388668006157987860985058677924323295357129561762856592478310410301955) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G019082P03LogH1 = N3.frac (9615004240085926883606234156140541179265123214860360948843061689313146052466721303357481297421613561) (28600643189807023548465023979486016323616584638396166363171544360532609992897618237620273854676966795) := rfl
  have hInt19 : (3863750562400466509446249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (28600643189807023548465023979486016323616584638396166363171544360532609992897618237620273854676966795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (110505751209631959653068622165025346954659773826381157767388668006157987860985058677924323295357129561762856592478310410301955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (54466562268950811851881 : Int) * (9615004240085926883606234156140541179265123214860360948843061689313146052466721303357481297421613561 : Int) * (110505751209631959653068622165025346954659773826381157767388668006157987860985058677924323295357129561762856592478310410301955 : Int) = (523696227158866218263793908333185227337258487329242803947713206113329305406910827532186480620229383644596983288369552958241 : Int) * 3863750562400466509446249 * 28600643189807023548465023979486016323616584638396166363171544360532609992897618237620273854676966795 := rfl
  have hBridge23 : ((q11EdgeS002G019082P03LogY ^ 2) * q11EdgeS002G019082P03LogH1) = N3.frac (523696227158866218263793908333185227337258487329242803947713206113329305406910827532186480620229383644596983288369552958241) (110505751209631959653068622165025346954659773826381157767388668006157987860985058677924323295357129561762856592478310410301955) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (110505751209631959653068622165025346954659773826381157767388668006157987860985058677924323295357129561762856592478310410301955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (110505751209631959653068622165025346954659773826381157767388668006157987860985058677924323295357129561762856592478310410301955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 110505751209631959653068622165025346954659773826381157767388668006157987860985058677924323295357129561762856592478310410301955 + (523696227158866218263793908333185227337258487329242803947713206113329305406910827532186480620229383644596983288369552958241 : Int) * 1) * (110505751209631959653068622165025346954659773826381157767388668006157987860985058677924323295357129561762856592478310410301955 : Int) = (111029447436790825871332416073358532181997032313710400571336381212271317166391969505456509775977358945407453575766679963260196 : Int) * 1 * 110505751209631959653068622165025346954659773826381157767388668006157987860985058677924323295357129561762856592478310410301955 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G019082P03LogY ^ 2) * q11EdgeS002G019082P03LogH1)) = N3.frac (111029447436790825871332416073358532181997032313710400571336381212271317166391969505456509775977358945407453575766679963260196) (110505751209631959653068622165025346954659773826381157767388668006157987860985058677924323295357129561762856592478310410301955) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (110505751209631959653068622165025346954659773826381157767388668006157987860985058677924323295357129561762856592478310410301955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (110505751209631959653068622165025346954659773826381157767388668006157987860985058677924323295357129561762856592478310410301955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (111029447436790825871332416073358532181997032313710400571336381212271317166391969505456509775977358945407453575766679963260196 : Int) * 110505751209631959653068622165025346954659773826381157767388668006157987860985058677924323295357129561762856592478310410301955 = (111029447436790825871332416073358532181997032313710400571336381212271317166391969505456509775977358945407453575766679963260196 : Int) * 110505751209631959653068622165025346954659773826381157767388668006157987860985058677924323295357129561762856592478310410301955 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G019082P03LogY ^ 2) * q11EdgeS002G019082P03LogH1)) = q11EdgeS002G019082P03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G019082P03LogY ^ 2) 0 5 q11EdgeS002G019082P03LogH1 q11EdgeS002G019082P03LogH0 q11EdgeS002G019082P03LogH1_exact hBridge32
theorem q11EdgeS002G019082P03LogP0_exact : (q11EdgeS002G019082P03LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G019082P03LogP0 := by
  have hBridge1 : q11EdgeS002G019082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G019082P03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G019082P03LogP1_exact : (q11EdgeS002G019082P03LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G019082P03LogP1 := by
  have hBridge1 : q11EdgeS002G019082P03LogP1 = N3.frac (54466562268950811851881) (3863750562400466509446249) := rfl
  have hBridge2 : q11EdgeS002G019082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G019082P03LogY = N3.frac (-233380723859) (1965642531693) := rfl
  have hInt4 : (1965642531693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1965642531693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3863750562400466509446249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-233380723859 : Int) * (-233380723859 : Int) * (3863750562400466509446249 : Int) = (54466562268950811851881 : Int) * 1965642531693 * 1965642531693 := rfl
  have hBridge8 : (q11EdgeS002G019082P03LogY * q11EdgeS002G019082P03LogY) = N3.frac (54466562268950811851881) (3863750562400466509446249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G019082P03LogY ^ 2) = (q11EdgeS002G019082P03LogY * q11EdgeS002G019082P03LogY) := pow_two q11EdgeS002G019082P03LogY
  have hBridge10 : (q11EdgeS002G019082P03LogY ^ 2) = N3.frac (54466562268950811851881) (3863750562400466509446249) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3863750562400466509446249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3863750562400466509446249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (54466562268950811851881 : Int) * (3863750562400466509446249 : Int) = (54466562268950811851881 : Int) * 1 * 3863750562400466509446249 := rfl
  have hBridge15 : (q11EdgeS002G019082P03LogP0 * (q11EdgeS002G019082P03LogY ^ 2)) = N3.frac (54466562268950811851881) (3863750562400466509446249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3863750562400466509446249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3863750562400466509446249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (54466562268950811851881 : Int) * 3863750562400466509446249 = (54466562268950811851881 : Int) * 3863750562400466509446249 := rfl
  have hBridge19 : (q11EdgeS002G019082P03LogP0 * (q11EdgeS002G019082P03LogY ^ 2)) = q11EdgeS002G019082P03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G019082P03LogY ^ 2) 0 q11EdgeS002G019082P03LogP0 q11EdgeS002G019082P03LogP1 q11EdgeS002G019082P03LogP0_exact hBridge19
theorem q11EdgeS002G019082P03LogP2_exact : (q11EdgeS002G019082P03LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G019082P03LogP2 := by
  have hBridge1 : q11EdgeS002G019082P03LogP2 = N3.frac (2966606405397496209696161802029893376683238161) (14928568408449921246030619190271938639548620170001) := rfl
  have hBridge2 : q11EdgeS002G019082P03LogP1 = N3.frac (54466562268950811851881) (3863750562400466509446249) := rfl
  have hBridge3 : q11EdgeS002G019082P03LogY = N3.frac (-233380723859) (1965642531693) := rfl
  have hInt4 : (1965642531693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1965642531693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3863750562400466509446249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-233380723859 : Int) * (-233380723859 : Int) * (3863750562400466509446249 : Int) = (54466562268950811851881 : Int) * 1965642531693 * 1965642531693 := rfl
  have hBridge8 : (q11EdgeS002G019082P03LogY * q11EdgeS002G019082P03LogY) = N3.frac (54466562268950811851881) (3863750562400466509446249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G019082P03LogY ^ 2) = (q11EdgeS002G019082P03LogY * q11EdgeS002G019082P03LogY) := pow_two q11EdgeS002G019082P03LogY
  have hBridge10 : (q11EdgeS002G019082P03LogY ^ 2) = N3.frac (54466562268950811851881) (3863750562400466509446249) := hBridge9.trans hBridge8
  have hInt11 : (3863750562400466509446249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3863750562400466509446249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (14928568408449921246030619190271938639548620170001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (54466562268950811851881 : Int) * (54466562268950811851881 : Int) * (14928568408449921246030619190271938639548620170001 : Int) = (2966606405397496209696161802029893376683238161 : Int) * 3863750562400466509446249 * 3863750562400466509446249 := rfl
  have hBridge15 : (q11EdgeS002G019082P03LogP1 * (q11EdgeS002G019082P03LogY ^ 2)) = N3.frac (2966606405397496209696161802029893376683238161) (14928568408449921246030619190271938639548620170001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (14928568408449921246030619190271938639548620170001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (14928568408449921246030619190271938639548620170001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2966606405397496209696161802029893376683238161 : Int) * 14928568408449921246030619190271938639548620170001 = (2966606405397496209696161802029893376683238161 : Int) * 14928568408449921246030619190271938639548620170001 := rfl
  have hBridge19 : (q11EdgeS002G019082P03LogP1 * (q11EdgeS002G019082P03LogY ^ 2)) = q11EdgeS002G019082P03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G019082P03LogY ^ 2) 1 q11EdgeS002G019082P03LogP1 q11EdgeS002G019082P03LogP2 q11EdgeS002G019082P03LogP1_exact hBridge19
theorem q11EdgeS002G019082P03LogP3_exact : (q11EdgeS002G019082P03LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G019082P03LogP3 := by
  have hBridge1 : q11EdgeS002G019082P03LogP3 = N3.frac (161580852507051063126828012155926162309844227634385475129392178830841) (57680264583982220444768029952046368931742024418847806891769219198751776249) := rfl
  have hBridge2 : q11EdgeS002G019082P03LogP2 = N3.frac (2966606405397496209696161802029893376683238161) (14928568408449921246030619190271938639548620170001) := rfl
  have hBridge3 : q11EdgeS002G019082P03LogY = N3.frac (-233380723859) (1965642531693) := rfl
  have hInt4 : (1965642531693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1965642531693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3863750562400466509446249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-233380723859 : Int) * (-233380723859 : Int) * (3863750562400466509446249 : Int) = (54466562268950811851881 : Int) * 1965642531693 * 1965642531693 := rfl
  have hBridge8 : (q11EdgeS002G019082P03LogY * q11EdgeS002G019082P03LogY) = N3.frac (54466562268950811851881) (3863750562400466509446249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G019082P03LogY ^ 2) = (q11EdgeS002G019082P03LogY * q11EdgeS002G019082P03LogY) := pow_two q11EdgeS002G019082P03LogY
  have hBridge10 : (q11EdgeS002G019082P03LogY ^ 2) = N3.frac (54466562268950811851881) (3863750562400466509446249) := hBridge9.trans hBridge8
  have hInt11 : (14928568408449921246030619190271938639548620170001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3863750562400466509446249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (57680264583982220444768029952046368931742024418847806891769219198751776249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2966606405397496209696161802029893376683238161 : Int) * (54466562268950811851881 : Int) * (57680264583982220444768029952046368931742024418847806891769219198751776249 : Int) = (161580852507051063126828012155926162309844227634385475129392178830841 : Int) * 14928568408449921246030619190271938639548620170001 * 3863750562400466509446249 := rfl
  have hBridge15 : (q11EdgeS002G019082P03LogP2 * (q11EdgeS002G019082P03LogY ^ 2)) = N3.frac (161580852507051063126828012155926162309844227634385475129392178830841) (57680264583982220444768029952046368931742024418847806891769219198751776249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (57680264583982220444768029952046368931742024418847806891769219198751776249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (57680264583982220444768029952046368931742024418847806891769219198751776249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (161580852507051063126828012155926162309844227634385475129392178830841 : Int) * 57680264583982220444768029952046368931742024418847806891769219198751776249 = (161580852507051063126828012155926162309844227634385475129392178830841 : Int) * 57680264583982220444768029952046368931742024418847806891769219198751776249 := rfl
  have hBridge19 : (q11EdgeS002G019082P03LogP2 * (q11EdgeS002G019082P03LogY ^ 2)) = q11EdgeS002G019082P03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G019082P03LogY ^ 2) 2 q11EdgeS002G019082P03LogP2 q11EdgeS002G019082P03LogP3 q11EdgeS002G019082P03LogP2_exact hBridge19
theorem q11EdgeS002G019082P03LogP4_exact : (q11EdgeS002G019082P03LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G019082P03LogP4 := by
  have hBridge1 : q11EdgeS002G019082P03LogP4 = N3.frac (8800753564545453628453716648359262421270767467543143193643492634683378210955457456646661921) (222862154725769014663363823216774153171038321857632465167570475536617740204397025228209926140340001) := rfl
  have hBridge2 : q11EdgeS002G019082P03LogP3 = N3.frac (161580852507051063126828012155926162309844227634385475129392178830841) (57680264583982220444768029952046368931742024418847806891769219198751776249) := rfl
  have hBridge3 : q11EdgeS002G019082P03LogY = N3.frac (-233380723859) (1965642531693) := rfl
  have hInt4 : (1965642531693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1965642531693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3863750562400466509446249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-233380723859 : Int) * (-233380723859 : Int) * (3863750562400466509446249 : Int) = (54466562268950811851881 : Int) * 1965642531693 * 1965642531693 := rfl
  have hBridge8 : (q11EdgeS002G019082P03LogY * q11EdgeS002G019082P03LogY) = N3.frac (54466562268950811851881) (3863750562400466509446249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G019082P03LogY ^ 2) = (q11EdgeS002G019082P03LogY * q11EdgeS002G019082P03LogY) := pow_two q11EdgeS002G019082P03LogY
  have hBridge10 : (q11EdgeS002G019082P03LogY ^ 2) = N3.frac (54466562268950811851881) (3863750562400466509446249) := hBridge9.trans hBridge8
  have hInt11 : (57680264583982220444768029952046368931742024418847806891769219198751776249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3863750562400466509446249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (222862154725769014663363823216774153171038321857632465167570475536617740204397025228209926140340001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (161580852507051063126828012155926162309844227634385475129392178830841 : Int) * (54466562268950811851881 : Int) * (222862154725769014663363823216774153171038321857632465167570475536617740204397025228209926140340001 : Int) = (8800753564545453628453716648359262421270767467543143193643492634683378210955457456646661921 : Int) * 57680264583982220444768029952046368931742024418847806891769219198751776249 * 3863750562400466509446249 := rfl
  have hBridge15 : (q11EdgeS002G019082P03LogP3 * (q11EdgeS002G019082P03LogY ^ 2)) = N3.frac (8800753564545453628453716648359262421270767467543143193643492634683378210955457456646661921) (222862154725769014663363823216774153171038321857632465167570475536617740204397025228209926140340001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (222862154725769014663363823216774153171038321857632465167570475536617740204397025228209926140340001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (222862154725769014663363823216774153171038321857632465167570475536617740204397025228209926140340001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8800753564545453628453716648359262421270767467543143193643492634683378210955457456646661921 : Int) * 222862154725769014663363823216774153171038321857632465167570475536617740204397025228209926140340001 = (8800753564545453628453716648359262421270767467543143193643492634683378210955457456646661921 : Int) * 222862154725769014663363823216774153171038321857632465167570475536617740204397025228209926140340001 := rfl
  have hBridge19 : (q11EdgeS002G019082P03LogP3 * (q11EdgeS002G019082P03LogY ^ 2)) = q11EdgeS002G019082P03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G019082P03LogY ^ 2) 3 q11EdgeS002G019082P03LogP3 q11EdgeS002G019082P03LogP4 q11EdgeS002G019082P03LogP3_exact hBridge19
theorem q11EdgeS002G019082P03LogP5_exact : (q11EdgeS002G019082P03LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G019082P03LogP5 := by
  have hBridge1 : q11EdgeS002G019082P03LogP5 = N3.frac (479346792037005767965134669012357315943620414742054988114168497921193325611287949983718005181248719721382934923401) (861083775659469815478456796091106599646699536309463567018612997450581723592091366321488233470315295286463817603727094106249) := rfl
  have hBridge2 : q11EdgeS002G019082P03LogP4 = N3.frac (8800753564545453628453716648359262421270767467543143193643492634683378210955457456646661921) (222862154725769014663363823216774153171038321857632465167570475536617740204397025228209926140340001) := rfl
  have hBridge3 : q11EdgeS002G019082P03LogY = N3.frac (-233380723859) (1965642531693) := rfl
  have hInt4 : (1965642531693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1965642531693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3863750562400466509446249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-233380723859 : Int) * (-233380723859 : Int) * (3863750562400466509446249 : Int) = (54466562268950811851881 : Int) * 1965642531693 * 1965642531693 := rfl
  have hBridge8 : (q11EdgeS002G019082P03LogY * q11EdgeS002G019082P03LogY) = N3.frac (54466562268950811851881) (3863750562400466509446249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G019082P03LogY ^ 2) = (q11EdgeS002G019082P03LogY * q11EdgeS002G019082P03LogY) := pow_two q11EdgeS002G019082P03LogY
  have hBridge10 : (q11EdgeS002G019082P03LogY ^ 2) = N3.frac (54466562268950811851881) (3863750562400466509446249) := hBridge9.trans hBridge8
  have hInt11 : (222862154725769014663363823216774153171038321857632465167570475536617740204397025228209926140340001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3863750562400466509446249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (861083775659469815478456796091106599646699536309463567018612997450581723592091366321488233470315295286463817603727094106249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8800753564545453628453716648359262421270767467543143193643492634683378210955457456646661921 : Int) * (54466562268950811851881 : Int) * (861083775659469815478456796091106599646699536309463567018612997450581723592091366321488233470315295286463817603727094106249 : Int) = (479346792037005767965134669012357315943620414742054988114168497921193325611287949983718005181248719721382934923401 : Int) * 222862154725769014663363823216774153171038321857632465167570475536617740204397025228209926140340001 * 3863750562400466509446249 := rfl
  have hBridge15 : (q11EdgeS002G019082P03LogP4 * (q11EdgeS002G019082P03LogY ^ 2)) = N3.frac (479346792037005767965134669012357315943620414742054988114168497921193325611287949983718005181248719721382934923401) (861083775659469815478456796091106599646699536309463567018612997450581723592091366321488233470315295286463817603727094106249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (861083775659469815478456796091106599646699536309463567018612997450581723592091366321488233470315295286463817603727094106249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (861083775659469815478456796091106599646699536309463567018612997450581723592091366321488233470315295286463817603727094106249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (479346792037005767965134669012357315943620414742054988114168497921193325611287949983718005181248719721382934923401 : Int) * 861083775659469815478456796091106599646699536309463567018612997450581723592091366321488233470315295286463817603727094106249 = (479346792037005767965134669012357315943620414742054988114168497921193325611287949983718005181248719721382934923401 : Int) * 861083775659469815478456796091106599646699536309463567018612997450581723592091366321488233470315295286463817603727094106249 := rfl
  have hBridge19 : (q11EdgeS002G019082P03LogP4 * (q11EdgeS002G019082P03LogY ^ 2)) = q11EdgeS002G019082P03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G019082P03LogY ^ 2) 4 q11EdgeS002G019082P03LogP4 q11EdgeS002G019082P03LogP5 q11EdgeS002G019082P03LogP4_exact hBridge19
theorem q11EdgeS002G019082P03LogP6_exact : (q11EdgeS002G019082P03LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G019082P03LogP6 := by
  have hBridge1 : q11EdgeS002G019082P03LogP6 = N3.frac (26108371896905389832178089141288338089993745941749755501928968961249070819636136216188132037438789039004049484332360811542337813692767281) (3327012922478193634156068568389527031112220507567063888650200273085382994185421069745450447798371677152302450389635103344512988369227624132560510001) := rfl
  have hBridge2 : q11EdgeS002G019082P03LogP5 = N3.frac (479346792037005767965134669012357315943620414742054988114168497921193325611287949983718005181248719721382934923401) (861083775659469815478456796091106599646699536309463567018612997450581723592091366321488233470315295286463817603727094106249) := rfl
  have hBridge3 : q11EdgeS002G019082P03LogY = N3.frac (-233380723859) (1965642531693) := rfl
  have hInt4 : (1965642531693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1965642531693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3863750562400466509446249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-233380723859 : Int) * (-233380723859 : Int) * (3863750562400466509446249 : Int) = (54466562268950811851881 : Int) * 1965642531693 * 1965642531693 := rfl
  have hBridge8 : (q11EdgeS002G019082P03LogY * q11EdgeS002G019082P03LogY) = N3.frac (54466562268950811851881) (3863750562400466509446249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G019082P03LogY ^ 2) = (q11EdgeS002G019082P03LogY * q11EdgeS002G019082P03LogY) := pow_two q11EdgeS002G019082P03LogY
  have hBridge10 : (q11EdgeS002G019082P03LogY ^ 2) = N3.frac (54466562268950811851881) (3863750562400466509446249) := hBridge9.trans hBridge8
  have hInt11 : (861083775659469815478456796091106599646699536309463567018612997450581723592091366321488233470315295286463817603727094106249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3863750562400466509446249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3327012922478193634156068568389527031112220507567063888650200273085382994185421069745450447798371677152302450389635103344512988369227624132560510001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (479346792037005767965134669012357315943620414742054988114168497921193325611287949983718005181248719721382934923401 : Int) * (54466562268950811851881 : Int) * (3327012922478193634156068568389527031112220507567063888650200273085382994185421069745450447798371677152302450389635103344512988369227624132560510001 : Int) = (26108371896905389832178089141288338089993745941749755501928968961249070819636136216188132037438789039004049484332360811542337813692767281 : Int) * 861083775659469815478456796091106599646699536309463567018612997450581723592091366321488233470315295286463817603727094106249 * 3863750562400466509446249 := rfl
  have hBridge15 : (q11EdgeS002G019082P03LogP5 * (q11EdgeS002G019082P03LogY ^ 2)) = N3.frac (26108371896905389832178089141288338089993745941749755501928968961249070819636136216188132037438789039004049484332360811542337813692767281) (3327012922478193634156068568389527031112220507567063888650200273085382994185421069745450447798371677152302450389635103344512988369227624132560510001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3327012922478193634156068568389527031112220507567063888650200273085382994185421069745450447798371677152302450389635103344512988369227624132560510001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3327012922478193634156068568389527031112220507567063888650200273085382994185421069745450447798371677152302450389635103344512988369227624132560510001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (26108371896905389832178089141288338089993745941749755501928968961249070819636136216188132037438789039004049484332360811542337813692767281 : Int) * 3327012922478193634156068568389527031112220507567063888650200273085382994185421069745450447798371677152302450389635103344512988369227624132560510001 = (26108371896905389832178089141288338089993745941749755501928968961249070819636136216188132037438789039004049484332360811542337813692767281 : Int) * 3327012922478193634156068568389527031112220507567063888650200273085382994185421069745450447798371677152302450389635103344512988369227624132560510001 := rfl
  have hBridge19 : (q11EdgeS002G019082P03LogP5 * (q11EdgeS002G019082P03LogY ^ 2)) = q11EdgeS002G019082P03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G019082P03LogY ^ 2) 5 q11EdgeS002G019082P03LogP5 q11EdgeS002G019082P03LogP6 q11EdgeS002G019082P03LogP5_exact hBridge19
def q11EdgeS002G019082P03LogPositive : QI := ⟨((1261919426057 : Rat) / 1099511627776), ((1261919426063 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G019082P03LogPositive_exact : logPos q11EdgeS002G019082P03LogArgument q11EdgeS002G019082P03LogK = q11EdgeS002G019082P03LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G019082P03LogArgument q11EdgeS002G019082P03LogK q11EdgeS002G019082P03LogDown q11EdgeS002G019082P03LogUp q11EdgeS002G019082P03LogY q11EdgeS002G019082P03LogH0 q11EdgeS002G019082P03LogP6 q11EdgeS002G019082P03LogPositive
    q11EdgeS002G019082P03LogDown_exact q11EdgeS002G019082P03LogUp_exact q11EdgeS002G019082P03LogY_exact q11EdgeS002G019082P03LogH0_exact q11EdgeS002G019082P03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G019082P03LogDown = N3.frac (866130903917) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G019082P03LogUp = N3.frac (433065451959) (549755813888) := rfl
  have hBridge6 : q11EdgeS002G019082P03LogY = N3.frac (-233380723859) (1965642531693) := rfl
  have hBridge7 : q11EdgeS002G019082P03LogH0 = N3.frac (111029447436790825871332416073358532181997032313710400571336381212271317166391969505456509775977358945407453575766679963260196) (110505751209631959653068622165025346954659773826381157767388668006157987860985058677924323295357129561762856592478310410301955) := rfl
  have hBridge8 : q11EdgeS002G019082P03LogP6 = N3.frac (26108371896905389832178089141288338089993745941749755501928968961249070819636136216188132037438789039004049484332360811542337813692767281) (3327012922478193634156068568389527031112220507567063888650200273085382994185421069745450447798371677152302450389635103344512988369227624132560510001) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (866130903917 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 866130903916 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G019082P03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1965642531693 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1965642531692 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-233380723859 : Int) * 1 < (0 : Int) * 1965642531693 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 233380723858 rfl
  have hBridge16 : q11EdgeS002G019082P03LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G019082P03LogY) = N3.frac (233380723859) (1965642531693) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-233380723859) (1965642531693))
  have hInt18 : (1965642531693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (110505751209631959653068622165025346954659773826381157767388668006157987860985058677924323295357129561762856592478310410301955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (217214804574337762339222636428719677827473145507554636786282312973143457773201432480521326332549604744360953040530761256097052414787359815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-233380723859 : Int) * (111029447436790825871332416073358532181997032313710400571336381212271317166391969505456509775977358945407453575766679963260196 : Int) * (217214804574337762339222636428719677827473145507554636786282312973143457773201432480521326332549604744360953040530761256097052414787359815 : Int) = (-25912132812463035089821983660011780685868214129563546855435331814301447933795930590508094501761305959874260379206365670718856068042216364 : Int) * 1965642531693 * 110505751209631959653068622165025346954659773826381157767388668006157987860985058677924323295357129561762856592478310410301955 := rfl
  have hBridge22 : (q11EdgeS002G019082P03LogY * q11EdgeS002G019082P03LogH0) = N3.frac (-25912132812463035089821983660011780685868214129563546855435331814301447933795930590508094501761305959874260379206365670718856068042216364) (217214804574337762339222636428719677827473145507554636786282312973143457773201432480521326332549604744360953040530761256097052414787359815) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (217214804574337762339222636428719677827473145507554636786282312973143457773201432480521326332549604744360953040530761256097052414787359815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (217214804574337762339222636428719677827473145507554636786282312973143457773201432480521326332549604744360953040530761256097052414787359815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-25912132812463035089821983660011780685868214129563546855435331814301447933795930590508094501761305959874260379206365670718856068042216364 : Int) * (217214804574337762339222636428719677827473145507554636786282312973143457773201432480521326332549604744360953040530761256097052414787359815 : Int) = (-51824265624926070179643967320023561371736428259127093710870663628602895867591861181016189003522611919748520758412731341437712136084432728 : Int) * 1 * 217214804574337762339222636428719677827473145507554636786282312973143457773201432480521326332549604744360953040530761256097052414787359815 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G019082P03LogY * q11EdgeS002G019082P03LogH0)) = N3.frac (-51824265624926070179643967320023561371736428259127093710870663628602895867591861181016189003522611919748520758412731341437712136084432728) (217214804574337762339222636428719677827473145507554636786282312973143457773201432480521326332549604744360953040530761256097052414787359815) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1965642531693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (3327012922478193634156068568389527031112220507567063888650200273085382994185421069745450447798371677152302450389635103344512988369227624132560510001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6539718103915363282628010858248892025222283096084996926069057113279032197043159769805671545279071841480638233327929878824572202038209650554917663912880885961693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (233380723859 : Int) * (26108371896905389832178089141288338089993745941749755501928968961249070819636136216188132037438789039004049484332360811542337813692767281 : Int) * (6539718103915363282628010858248892025222283096084996926069057113279032197043159769805671545279071841480638233327929878824572202038209650554917663912880885961693 : Int) = (6093190732079752801072300974393300067277861912668501588076450646977851468677835901127911568622533074327160053085742045536115481184725509872611257379 : Int) * 1965642531693 * 3327012922478193634156068568389527031112220507567063888650200273085382994185421069745450447798371677152302450389635103344512988369227624132560510001 := rfl
  have hBridge32 : ((-q11EdgeS002G019082P03LogY) * q11EdgeS002G019082P03LogP6) = N3.frac (6093190732079752801072300974393300067277861912668501588076450646977851468677835901127911568622533074327160053085742045536115481184725509872611257379) (6539718103915363282628010858248892025222283096084996926069057113279032197043159769805671545279071841480638233327929878824572202038209650554917663912880885961693) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1965642531693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1965642531693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3863750562400466509446249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-233380723859 : Int) * (-233380723859 : Int) * (3863750562400466509446249 : Int) = (54466562268950811851881 : Int) * 1965642531693 * 1965642531693 := rfl
  have hBridge37 : (q11EdgeS002G019082P03LogY * q11EdgeS002G019082P03LogY) = N3.frac (54466562268950811851881) (3863750562400466509446249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G019082P03LogY ^ 2) = (q11EdgeS002G019082P03LogY * q11EdgeS002G019082P03LogY) := pow_two q11EdgeS002G019082P03LogY
  have hBridge39 : (q11EdgeS002G019082P03LogY ^ 2) = N3.frac (54466562268950811851881) (3863750562400466509446249) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3863750562400466509446249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3863750562400466509446249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3863750562400466509446249 - (54466562268950811851881 : Int) * 1) * (3863750562400466509446249 : Int) = (3809284000131515697594368 : Int) * 1 * 3863750562400466509446249 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G019082P03LogY ^ 2)) = N3.frac (3809284000131515697594368) (3863750562400466509446249) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (6539718103915363282628010858248892025222283096084996926069057113279032197043159769805671545279071841480638233327929878824572202038209650554917663912880885961693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3863750562400466509446249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (6447528932390016664098870463468380871383023009045926683015309036336247762495761003525071572061113860277328441974279179678517460759542129868280355188559866494976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3809284000131515697594368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (6093190732079752801072300974393300067277861912668501588076450646977851468677835901127911568622533074327160053085742045536115481184725509872611257379 : Int) * 3863750562400466509446249 * (6447528932390016664098870463468380871383023009045926683015309036336247762495761003525071572061113860277328441974279179678517460759542129868280355188559866494976 : Int) = (6093190732079752801072300974393300067277861912668501588076450646977851468677835901127911568622533074327160053085742045536115481184725509872611257379 : Int) * 6539718103915363282628010858248892025222283096084996926069057113279032197043159769805671545279071841480638233327929878824572202038209650554917663912880885961693 * (3809284000131515697594368 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G019082P03LogY) * q11EdgeS002G019082P03LogP6) / ((1 : Rat) - (q11EdgeS002G019082P03LogY ^ 2))) = N3.frac (6093190732079752801072300974393300067277861912668501588076450646977851468677835901127911568622533074327160053085742045536115481184725509872611257379) (6447528932390016664098870463468380871383023009045926683015309036336247762495761003525071572061113860277328441974279179678517460759542129868280355188559866494976) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (6447528932390016664098870463468380871383023009045926683015309036336247762495761003525071572061113860277328441974279179678517460759542129868280355188559866494976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (3223764466195008332049435231734190435691511504522963341507654518168123881247880501762535786030556930138664220987139589839258730379771064934140177594279933247488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (6093190732079752801072300974393300067277861912668501588076450646977851468677835901127911568622533074327160053085742045536115481184725509872611257379 : Int) * (3223764466195008332049435231734190435691511504522963341507654518168123881247880501762535786030556930138664220987139589839258730379771064934140177594279933247488 : Int) = (6093190732079752801072300974393300067277861912668501588076450646977851468677835901127911568622533074327160053085742045536115481184725509872611257379 : Int) * 1 * 6447528932390016664098870463468380871383023009045926683015309036336247762495761003525071572061113860277328441974279179678517460759542129868280355188559866494976 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G019082P03LogY) * q11EdgeS002G019082P03LogP6) / ((1 : Rat) - (q11EdgeS002G019082P03LogY ^ 2)))) = N3.frac (6093190732079752801072300974393300067277861912668501588076450646977851468677835901127911568622533074327160053085742045536115481184725509872611257379) (3223764466195008332049435231734190435691511504522963341507654518168123881247880501762535786030556930138664220987139589839258730379771064934140177594279933247488) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS002G019082P03LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS002G019082P03LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS002G019082P03LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G019082P03LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((433065451959 : Int) * 1099511627776 - (866130903917 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS002G019082P03LogUp - q11EdgeS002G019082P03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (866130903917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (866130903917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (866130903917 : Int) = (1 : Int) * 1099511627776 * (866130903917 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G019082P03LogUp - q11EdgeS002G019082P03LogDown) / q11EdgeS002G019082P03LogDown) = N3.frac (1) (866130903917) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (217214804574337762339222636428719677827473145507554636786282312973143457773201432480521326332549604744360953040530761256097052414787359815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (3223764466195008332049435231734190435691511504522963341507654518168123881247880501762535786030556930138664220987139589839258730379771064934140177594279933247488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (1241149319485078207839032564217663317741231929241340886480446989494727694280433993178576277621764418103385725080048742088114611196211859999643968373797774300282880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-51824265624926070179643967320023561371736428259127093710870663628602895867591861181016189003522611919748520758412731341437712136084432728 : Int) * 3223764466195008332049435231734190435691511504522963341507654518168123881247880501762535786030556930138664220987139589839258730379771064934140177594279933247488 - (6093190732079752801072300974393300067277861912668501588076450646977851468677835901127911568622533074327160053085742045536115481184725509872611257379 : Int) * 217214804574337762339222636428719677827473145507554636786282312973143457773201432480521326332549604744360953040530761256097052414787359815) * (1241149319485078207839032564217663317741231929241340886480446989494727694280433993178576277621764418103385725080048742088114611196211859999643968373797774300282880 : Int) = (-296120018797740755578110007147600058891410982550303949777636491254873350230278716184815389608742329707361024437948124823961893085688558813441476983260100625604771 : Int) * 217214804574337762339222636428719677827473145507554636786282312973143457773201432480521326332549604744360953040530761256097052414787359815 * 3223764466195008332049435231734190435691511504522963341507654518168123881247880501762535786030556930138664220987139589839258730379771064934140177594279933247488 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G019082P03LogY * q11EdgeS002G019082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS002G019082P03LogY) * q11EdgeS002G019082P03LogP6) / ((1 : Rat) - (q11EdgeS002G019082P03LogY ^ 2))))) = N3.frac (-296120018797740755578110007147600058891410982550303949777636491254873350230278716184815389608742329707361024437948124823961893085688558813441476983260100625604771) (1241149319485078207839032564217663317741231929241340886480446989494727694280433993178576277621764418103385725080048742088114611196211859999643968373797774300282880) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G019082P03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (1241149319485078207839032564217663317741231929241340886480446989494727694280433993178576277621764418103385725080048742088114611196211859999643968373797774300282880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (118365222881801434310820824071661311887858574794897164009136866521332520893138312642915370714355890093172619350437998017131291503544984817470928990726258688000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-296120018797740755578110007147600058891410982550303949777636491254873350230278716184815389608742329707361024437948124823961893085688558813441476983260100625604771 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 1241149319485078207839032564217663317741231929241340886480446989494727694280433993178576277621764418103385725080048742088114611196211859999643968373797774300282880) * (118365222881801434310820824071661311887858574794897164009136866521332520893138312642915370714355890093172619350437998017131291503544984817470928990726258688000000000000000000000 : Int) = (135848835383626246220740397728865266711592063750035838728257404905050356425540359634299904236502591950889057457141546927297935048404190955926662757198865931438278774306531507917 : Int) * 1241149319485078207839032564217663317741231929241340886480446989494727694280433993178576277621764418103385725080048742088114611196211859999643968373797774300282880 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G019082P03LogY * q11EdgeS002G019082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS002G019082P03LogY) * q11EdgeS002G019082P03LogP6) / ((1 : Rat) - (q11EdgeS002G019082P03LogY ^ 2))))) + ((q11EdgeS002G019082P03LogK : Rat) * L2.lo)) = N3.frac (135848835383626246220740397728865266711592063750035838728257404905050356425540359634299904236502591950889057457141546927297935048404190955926662757198865931438278774306531507917) (118365222881801434310820824071661311887858574794897164009136866521332520893138312642915370714355890093172619350437998017131291503544984817470928990726258688000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (217214804574337762339222636428719677827473145507554636786282312973143457773201432480521326332549604744360953040530761256097052414787359815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3223764466195008332049435231734190435691511504522963341507654518168123881247880501762535786030556930138664220987139589839258730379771064934140177594279933247488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (1241149319485078207839032564217663317741231929241340886480446989494727694280433993178576277621764418103385725080048742088114611196211859999643968373797774300282880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-51824265624926070179643967320023561371736428259127093710870663628602895867591861181016189003522611919748520758412731341437712136084432728 : Int) * 3223764466195008332049435231734190435691511504522963341507654518168123881247880501762535786030556930138664220987139589839258730379771064934140177594279933247488 + (6093190732079752801072300974393300067277861912668501588076450646977851468677835901127911568622533074327160053085742045536115481184725509872611257379 : Int) * 217214804574337762339222636428719677827473145507554636786282312973143457773201432480521326332549604744360953040530761256097052414787359815) * (1241149319485078207839032564217663317741231929241340886480446989494727694280433993178576277621764418103385725080048742088114611196211859999643968373797774300282880 : Int) = (-296120018793048998714408597490774387141128141498499996104881745032054483232105770553933455964873837799521673970716211583085871710625749892929238340658189957422941 : Int) * 217214804574337762339222636428719677827473145507554636786282312973143457773201432480521326332549604744360953040530761256097052414787359815 * 3223764466195008332049435231734190435691511504522963341507654518168123881247880501762535786030556930138664220987139589839258730379771064934140177594279933247488 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G019082P03LogY * q11EdgeS002G019082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS002G019082P03LogY) * q11EdgeS002G019082P03LogP6) / ((1 : Rat) - (q11EdgeS002G019082P03LogY ^ 2))))) = N3.frac (-296120018793048998714408597490774387141128141498499996104881745032054483232105770553933455964873837799521673970716211583085871710625749892929238340658189957422941) (1241149319485078207839032564217663317741231929241340886480446989494727694280433993178576277621764418103385725080048742088114611196211859999643968373797774300282880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (1241149319485078207839032564217663317741231929241340886480446989494727694280433993178576277621764418103385725080048742088114611196211859999643968373797774300282880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (866130903917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (1241149319485078207839032564217663317741231929241340886480446989494727694280433993178576277621764418103385725080048742088114611196211859999643968373797774300282880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-296120018793048998714408597490774387141128141498499996104881745032054483232105770553933455964873837799521673970716211583085871710625749892929238340658189957422941 : Int) * 866130903917 + (1 : Int) * 1241149319485078207839032564217663317741231929241340886480446989494727694280433993178576277621764418103385725080048742088114611196211859999643968373797774300282880) * (1241149319485078207839032564217663317741231929241340886480446989494727694280433993178576277621764418103385725080048742088114611196211859999643968373797774300282880 : Int) = (-296120018791616017494281142427573442478306894648317872343822115229665632939918295081366789001329480033947769321487785240078939667755599665897927691519589596094301 : Int) * 1241149319485078207839032564217663317741231929241340886480446989494727694280433993178576277621764418103385725080048742088114611196211859999643968373797774300282880 * 866130903917 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G019082P03LogY * q11EdgeS002G019082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS002G019082P03LogY) * q11EdgeS002G019082P03LogP6) / ((1 : Rat) - (q11EdgeS002G019082P03LogY ^ 2))))) + ((q11EdgeS002G019082P03LogUp - q11EdgeS002G019082P03LogDown) / q11EdgeS002G019082P03LogDown)) = N3.frac (-296120018791616017494281142427573442478306894648317872343822115229665632939918295081366789001329480033947769321487785240078939667755599665897927691519589596094301) (1241149319485078207839032564217663317741231929241340886480446989494727694280433993178576277621764418103385725080048742088114611196211859999643968373797774300282880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G019082P03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (1241149319485078207839032564217663317741231929241340886480446989494727694280433993178576277621764418103385725080048742088114611196211859999643968373797774300282880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (118365222881801434310820824071661311887858574794897164009136866521332520893138312642915370714355890093172619350437998017131291503544984817470928990726258688000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-296120018791616017494281142427573442478306894648317872343822115229665632939918295081366789001329480033947769321487785240078939667755599665897927691519589596094301 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 1241149319485078207839032564217663317741231929241340886480446989494727694280433993178576277621764418103385725080048742088114611196211859999643968373797774300282880) * (118365222881801434310820824071661311887858574794897164009136866521332520893138312642915370714355890093172619350437998017131291503544984817470928990726258688000000000000000000000 : Int) = (135848835384210346761503409981577208700420928136634559666872902483069536634063281681193792328159631370041356162405053665969211605191019629453405550676204221606064222070698869043 : Int) * 1241149319485078207839032564217663317741231929241340886480446989494727694280433993178576277621764418103385725080048742088114611196211859999643968373797774300282880 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G019082P03LogY * q11EdgeS002G019082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS002G019082P03LogY) * q11EdgeS002G019082P03LogP6) / ((1 : Rat) - (q11EdgeS002G019082P03LogY ^ 2))))) + ((q11EdgeS002G019082P03LogUp - q11EdgeS002G019082P03LogDown) / q11EdgeS002G019082P03LogDown)) + ((q11EdgeS002G019082P03LogK : Rat) * L2.hi)) = N3.frac (135848835384210346761503409981577208700420928136634559666872902483069536634063281681193792328159631370041356162405053665969211605191019629453405550676204221606064222070698869043) (118365222881801434310820824071661311887858574794897164009136866521332520893138312642915370714355890093172619350437998017131291503544984817470928990726258688000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (118365222881801434310820824071661311887858574794897164009136866521332520893138312642915370714355890093172619350437998017131291503544984817470928990726258688000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1261919426057 : Int) * 118365222881801434310820824071661311887858574794897164009136866521332520893138312642915370714355890093172619350437998017131291503544984817470928990726258688000000000000000000000 ≤ (135848835383626246220740397728865266711592063750035838728257404905050356425540359634299904236502591950889057457141546927297935048404190955926662757198865931438278774306531507917 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13009864012441261711690367432812890322432119696729290518091204376801242028340390154512436351378950156043008729620266625765527387568824387238703257022474797444583858452501102592 rfl
  have hInt115 : (135848835383626246220740397728865266711592063750035838728257404905050356425540359634299904236502591950889057457141546927297935048404190955926662757198865931438278774306531507917 : Int) * 1099511627776 < ((1261919426057 : Int)+1) * 118365222881801434310820824071661311887858574794897164009136866521332520893138312642915370714355890093172619350437998017131291503544984817470928990726258688000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 105355358869360172599130456638848421565426455098167873491045662144531278864797922488402934362976939937129610620817731391365764115976160430232225733703783890555416141547498897407 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G019082P03LogY * q11EdgeS002G019082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS002G019082P03LogY) * q11EdgeS002G019082P03LogP6) / ((1 : Rat) - (q11EdgeS002G019082P03LogY ^ 2))))) + ((q11EdgeS002G019082P03LogK : Rat) * L2.lo))) = N3.frac (1261919426057) 1099511627776 := root129_rdn_cert (1261919426057 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (118365222881801434310820824071661311887858574794897164009136866521332520893138312642915370714355890093172619350437998017131291503544984817470928990726258688000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1261919426063 : Int)-1) * 118365222881801434310820824071661311887858574794897164009136866521332520893138312642915370714355890093172619350437998017131291503544984817470928990726258688000000000000000000000 < (135848835384210346761503409981577208700420928136634559666872902483069536634063281681193792328159631370041356162405053665969211605191019629453405550676204221606064222070698869043 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 63409085962615533189926253645813820485854665058943788260461260592259765950905527343349279660740999166635465223830610868663564936063747823429677093585575185749258855391185338367 rfl
  have hInt119 : (135848835384210346761503409981577208700420928136634559666872902483069536634063281681193792328159631370041356162405053665969211605191019629453405550676204221606064222070698869043 : Int) * 1099511627776 ≤ (1261919426063 : Int) * 118365222881801434310820824071661311887858574794897164009136866521332520893138312642915370714355890093172619350437998017131291503544984817470928990726258688000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 54956136919185901120894570425847491402003909735953375748675605929072754942232785299566091053614890926537154126607387148467726567481236994041251897140683502250741144608814661632 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G019082P03LogY * q11EdgeS002G019082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS002G019082P03LogY) * q11EdgeS002G019082P03LogP6) / ((1 : Rat) - (q11EdgeS002G019082P03LogY ^ 2))))) + ((q11EdgeS002G019082P03LogUp - q11EdgeS002G019082P03LogDown) / q11EdgeS002G019082P03LogDown)) + ((q11EdgeS002G019082P03LogK : Rat) * L2.hi))) = N3.frac (1261919426063) 1099511627776 := root129_rup_cert (1261919426063 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G019082P03LogPositive.lo = N3.frac (1261919426057) (1099511627776) := rfl
  have hBridge122 : q11EdgeS002G019082P03LogPositive.hi = N3.frac (1261919426063) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1261919426057 : Int) * 1099511627776 = (1261919426057 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G019082P03LogY * q11EdgeS002G019082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS002G019082P03LogY) * q11EdgeS002G019082P03LogP6) / ((1 : Rat) - (q11EdgeS002G019082P03LogY ^ 2))))) + ((q11EdgeS002G019082P03LogK : Rat) * L2.lo))) = q11EdgeS002G019082P03LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1261919426063 : Int) * 1099511627776 = (1261919426063 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G019082P03LogY * q11EdgeS002G019082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS002G019082P03LogY) * q11EdgeS002G019082P03LogP6) / ((1 : Rat) - (q11EdgeS002G019082P03LogY ^ 2))))) + ((q11EdgeS002G019082P03LogUp - q11EdgeS002G019082P03LogDown) / q11EdgeS002G019082P03LogDown)) + ((q11EdgeS002G019082P03LogK : Rat) * L2.hi))) = q11EdgeS002G019082P03LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G019082P03LogValue : QI := ⟨((1261919426057 : Rat) / 1099511627776), ((1261919426063 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G019082P03LogValue_exact : logI q11EdgeS002G019082P03LogArgument = q11EdgeS002G019082P03LogValue := by
  refine q11LogI082_exact q11EdgeS002G019082P03LogArgument q11EdgeS002G019082P03LogK q11EdgeS002G019082P03LogPositive q11EdgeS002G019082P03LogValue q11EdgeS002G019082P03LogK_exact q11EdgeS002G019082P03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G019082P03LogArgument = N3.frac (311320254716375725024300611401369235721201) (98801531753008755564531440705087251562500) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (98801531753008755564531440705087251562500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 98801531753008755564531440705087251562499 rfl
  have hInt7 : (0 : Int) * 98801531753008755564531440705087251562500 < (311320254716375725024300611401369235721201 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 311320254716375725024300611401369235721200 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G019082P03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G019082P03LogPositive.lo = N3.frac (1261919426057) (1099511627776) := rfl
  have hBridge10 : q11EdgeS002G019082P03LogPositive.hi = N3.frac (1261919426063) (1099511627776) := rfl
  have hBridge11 : q11EdgeS002G019082P03LogValue.lo = N3.frac (1261919426057) (1099511627776) := rfl
  have hBridge12 : q11EdgeS002G019082P03LogValue.hi = N3.frac (1261919426063) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1261919426057 : Int) * 1099511627776 = (1261919426057 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS002G019082P03LogPositive.lo = q11EdgeS002G019082P03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1261919426063 : Int) * 1099511627776 = (1261919426063 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS002G019082P03LogPositive.hi = q11EdgeS002G019082P03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G019082P03AtanMagnitude : Rat := ((555271124732390319399 : Rat) / 54719582918750000000)
def q11EdgeS002G019082P03AtanReduced : Rat := ((54719582918750000000 : Rat) / 555271124732390319399)
def q11EdgeS002G019082P03AtanRatio : Rat := ((54719582918750000000 : Rat) / 555271124732390319399)
def q11EdgeS002G019082P03AtanDown : Rat := ((108352145477 : Rat) / 1099511627776)
def q11EdgeS002G019082P03AtanUp : Rat := ((54176072739 : Rat) / 549755813888)
def q11EdgeS002G019082P03AtanIndex : Nat := 0
theorem q11EdgeS002G019082P03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G019082P03AtanArgument = q11EdgeS002G019082P03AtanMagnitude := by
  have hBridge1 : q11EdgeS002G019082P03AtanArgument = N3.frac (555271124732390319399) (54719582918750000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (54719582918750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 54719582918749999999 rfl
  have hInt5 : (0 : Int) * 54719582918750000000 ≤ (555271124732390319399 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 555271124732390319399 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G019082P03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G019082P03AtanMagnitude = N3.frac (555271124732390319399) (54719582918750000000) := rfl
  have hInt8 : (54719582918750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (54719582918750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (555271124732390319399 : Int) * 54719582918750000000 = (555271124732390319399 : Int) * 54719582918750000000 := rfl
  have hBridge11 : q11EdgeS002G019082P03AtanArgument = q11EdgeS002G019082P03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G019082P03AtanReduced_exact : q11AtanPArg082 q11EdgeS002G019082P03AtanMagnitude = q11EdgeS002G019082P03AtanReduced := by
  have hBridge1 : q11EdgeS002G019082P03AtanMagnitude = N3.frac (555271124732390319399) (54719582918750000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (54719582918750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 54719582918749999999 rfl
  have hInt5 : (1 : Int) * 54719582918750000000 < (555271124732390319399 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 500551541813640319398 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G019082P03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (54719582918750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (555271124732390319399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (555271124732390319399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 54719582918750000000 * (555271124732390319399 : Int) = (54719582918750000000 : Int) * 1 * (555271124732390319399 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G019082P03AtanMagnitude) = N3.frac (54719582918750000000) (555271124732390319399) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G019082P03AtanReduced = N3.frac (54719582918750000000) (555271124732390319399) := rfl
  have hInt14 : (555271124732390319399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (555271124732390319399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (54719582918750000000 : Int) * 555271124732390319399 = (54719582918750000000 : Int) * 555271124732390319399 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G019082P03AtanMagnitude) = q11EdgeS002G019082P03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G019082P03AtanIndex_exact : atIdx q11EdgeS002G019082P03AtanReduced = q11EdgeS002G019082P03AtanIndex := by
  have hBridge1 : q11EdgeS002G019082P03AtanReduced = N3.frac (54719582918750000000) (555271124732390319399) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (555271124732390319399 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 555271124732390319398 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (54719582918750000000 : Int) * 8 < (1 : Int) * 555271124732390319399 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 117514461382390319398 rfl
  have hBridge13 : q11EdgeS002G019082P03AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G019082P03AtanIndex]
theorem q11EdgeS002G019082P03AtanRatio_exact : (q11EdgeS002G019082P03AtanReduced - (q11EdgeS002G019082P03AtanIndex : Rat) / 4) / (1 + q11EdgeS002G019082P03AtanReduced * ((q11EdgeS002G019082P03AtanIndex : Rat) / 4)) = q11EdgeS002G019082P03AtanRatio := by
  have hBridge1 : q11EdgeS002G019082P03AtanReduced = N3.frac (54719582918750000000) (555271124732390319399) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G019082P03AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G019082P03AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G019082P03AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G019082P03AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (555271124732390319399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (555271124732390319399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((54719582918750000000 : Int) * 1 - (0 : Int) * 555271124732390319399) * (555271124732390319399 : Int) = (54719582918750000000 : Int) * 555271124732390319399 * 1 := rfl
  have hBridge16 : (q11EdgeS002G019082P03AtanReduced - ((q11EdgeS002G019082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (54719582918750000000) (555271124732390319399) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (555271124732390319399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (54719582918750000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 555271124732390319399 * 1 := rfl
  have hBridge22 : (q11EdgeS002G019082P03AtanReduced * ((q11EdgeS002G019082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G019082P03AtanReduced * ((q11EdgeS002G019082P03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (555271124732390319399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (555271124732390319399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (54719582918750000000 : Int) * 1 * (555271124732390319399 : Int) = (54719582918750000000 : Int) * 555271124732390319399 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G019082P03AtanReduced - ((q11EdgeS002G019082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G019082P03AtanReduced * ((q11EdgeS002G019082P03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (54719582918750000000) (555271124732390319399) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G019082P03AtanRatio = N3.frac (54719582918750000000) (555271124732390319399) := rfl
  have hInt35 : (555271124732390319399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (555271124732390319399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (54719582918750000000 : Int) * 555271124732390319399 = (54719582918750000000 : Int) * 555271124732390319399 := rfl
  have hBridge38 : ((q11EdgeS002G019082P03AtanReduced - ((q11EdgeS002G019082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G019082P03AtanReduced * ((q11EdgeS002G019082P03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G019082P03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G019082P03AtanDown_exact : rdn q11EdgeS002G019082P03AtanRatio = q11EdgeS002G019082P03AtanDown := by
  have hBridge1 : q11EdgeS002G019082P03AtanRatio = N3.frac (54719582918750000000) (555271124732390319399) := rfl
  have hInt2 : 0 < (555271124732390319399 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (108352145477 : Int) * 555271124732390319399 ≤ (54719582918750000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 37249069733056791677 rfl
  have hInt4 : (54719582918750000000 : Int) * 1099511627776 < ((108352145477 : Int)+1) * 555271124732390319399 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 518022054999333527721 rfl
  have hBridge5 : (rdn q11EdgeS002G019082P03AtanRatio) = N3.frac (108352145477) 1099511627776 := root129_rdn_cert (108352145477 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G019082P03AtanDown = N3.frac (108352145477) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (108352145477 : Int) * 1099511627776 = (108352145477 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G019082P03AtanRatio) = q11EdgeS002G019082P03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G019082P03AtanUp_exact : rup q11EdgeS002G019082P03AtanRatio = q11EdgeS002G019082P03AtanUp := by
  have hBridge1 : q11EdgeS002G019082P03AtanRatio = N3.frac (54719582918750000000) (555271124732390319399) := rfl
  have hInt2 : 0 < (555271124732390319399 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((108352145478 : Int)-1) * 555271124732390319399 < (54719582918750000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 37249069733056791676 rfl
  have hInt4 : (54719582918750000000 : Int) * 1099511627776 ≤ (108352145478 : Int) * 555271124732390319399 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 518022054999333527722 rfl
  have hBridge5 : (rup q11EdgeS002G019082P03AtanRatio) = N3.frac (108352145478) 1099511627776 := root129_rup_cert (108352145478 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G019082P03AtanUp = N3.frac (54176072739) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (108352145478 : Int) * 549755813888 = (54176072739 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G019082P03AtanRatio) = q11EdgeS002G019082P03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G019082P03AtanH0 : Rat := ((8918699624824476249686901841476279683918974192888493718555249537068108132261188518325033564992925512520272101453859992897053 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS002G019082P03AtanH1 : Rat := ((2452789013775099006281628035588015600733629049724377512958645273330387029919593248451349928903395803 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS002G019082P03AtanH2 : Rat := ((1215995298143026918765894515287033269998026630689476686244556526456006210413 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS002G019082P03AtanH3 : Rat := ((143604483302098558759201740460244514908891705531599 : Rat) / (693 * 2 ^ 160))
def q11EdgeS002G019082P03AtanH4 : Rat := ((13192522328895700177750175 : Rat) / (99 * 2 ^ 80))
def q11EdgeS002G019082P03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G019082P03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G019082P03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G019082P03AtanP1 : Rat := ((11740187429468971557529 : Rat) / (1 * 2 ^ 80))
def q11EdgeS002G019082P03AtanP2 : Rat := ((137832000879061258009740966527653176156585841 : Rat) / (1 * 2 ^ 160))
def q11EdgeS002G019082P03AtanP3 : Rat := ((1618173524098911218736478310106493947311782990938870656844758346889 : Rat) / (1 * 2 ^ 240))
def q11EdgeS002G019082P03AtanP4 : Rat := ((18997660466325543400745929130547361731993351342124768324780457014657820665081157601677281 : Rat) / (1 * 2 ^ 320))
def q11EdgeS002G019082P03AtanP5 : Rat := ((223036094596074784873331064945582141899823059542148176284913685777881189961866737480263276854749461653383798649 : Rat) / (1 * 2 ^ 400))
def q11EdgeS002G019082P03AtanP6 : Rat := ((2618485554094689606781667298021115709921186771675414426198410911974379664730449898332958622532933118491127219543918643006636055978321 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS002G019082P03AtanH6_exact : hsum (-q11EdgeS002G019082P03AtanDown ^ 2) 6 0 = q11EdgeS002G019082P03AtanH6 := by
  have hBridge1 : q11EdgeS002G019082P03AtanDown = N3.frac (108352145477) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (108352145477 : Int) * (108352145477 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11740187429468971557529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G019082P03AtanDown * q11EdgeS002G019082P03AtanDown) = N3.frac (11740187429468971557529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G019082P03AtanDown ^ 2) = (q11EdgeS002G019082P03AtanDown * q11EdgeS002G019082P03AtanDown) := pow_two q11EdgeS002G019082P03AtanDown
  have hBridge8 : (q11EdgeS002G019082P03AtanDown ^ 2) = N3.frac (11740187429468971557529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G019082P03AtanDown ^ 2)) = N3.frac (-11740187429468971557529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11740187429468971557529) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G019082P03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G019082P03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G019082P03AtanH5_exact : hsum (-q11EdgeS002G019082P03AtanDown ^ 2) 5 1 = q11EdgeS002G019082P03AtanH5 := by
  have hBridge1 : q11EdgeS002G019082P03AtanDown = N3.frac (108352145477) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (108352145477 : Int) * (108352145477 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11740187429468971557529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G019082P03AtanDown * q11EdgeS002G019082P03AtanDown) = N3.frac (11740187429468971557529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G019082P03AtanDown ^ 2) = (q11EdgeS002G019082P03AtanDown * q11EdgeS002G019082P03AtanDown) := pow_two q11EdgeS002G019082P03AtanDown
  have hBridge8 : (q11EdgeS002G019082P03AtanDown ^ 2) = N3.frac (11740187429468971557529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G019082P03AtanDown ^ 2)) = N3.frac (-11740187429468971557529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11740187429468971557529) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G019082P03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G019082P03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-11740187429468971557529 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G019082P03AtanDown ^ 2)) * q11EdgeS002G019082P03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G019082P03AtanDown ^ 2)) * q11EdgeS002G019082P03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G019082P03AtanDown ^ 2)) * q11EdgeS002G019082P03AtanH6)) = q11EdgeS002G019082P03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G019082P03AtanDown ^ 2) 5 0 q11EdgeS002G019082P03AtanH6 q11EdgeS002G019082P03AtanH5 q11EdgeS002G019082P03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_107cf330ad2f2a75 : q11EdgeS002G019082P03AtanH4 = N3.frac (13192522328895700177750175) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G019082P03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G019082P03AtanH4_exact : hsum (-q11EdgeS002G019082P03AtanDown ^ 2) 4 2 = q11EdgeS002G019082P03AtanH4 := by
  have hBridge1 : q11EdgeS002G019082P03AtanDown = N3.frac (108352145477) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (108352145477 : Int) * (108352145477 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11740187429468971557529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G019082P03AtanDown * q11EdgeS002G019082P03AtanDown) = N3.frac (11740187429468971557529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G019082P03AtanDown ^ 2) = (q11EdgeS002G019082P03AtanDown * q11EdgeS002G019082P03AtanDown) := pow_two q11EdgeS002G019082P03AtanDown
  have hBridge8 : (q11EdgeS002G019082P03AtanDown ^ 2) = N3.frac (11740187429468971557529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G019082P03AtanDown ^ 2)) = N3.frac (-11740187429468971557529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11740187429468971557529) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G019082P03AtanH4 = N3.frac (13192522328895700177750175) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_107cf330ad2f2a75
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G019082P03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-11740187429468971557529 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-11740187429468971557529 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G019082P03AtanDown ^ 2)) * q11EdgeS002G019082P03AtanH5) = N3.frac (-11740187429468971557529) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-11740187429468971557529 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13192522328895700177750175 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G019082P03AtanDown ^ 2)) * q11EdgeS002G019082P03AtanH5)) = N3.frac (13192522328895700177750175) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13192522328895700177750175 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13192522328895700177750175 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G019082P03AtanDown ^ 2)) * q11EdgeS002G019082P03AtanH5)) = q11EdgeS002G019082P03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G019082P03AtanDown ^ 2) 4 1 q11EdgeS002G019082P03AtanH5 q11EdgeS002G019082P03AtanH4 q11EdgeS002G019082P03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_67fbb9e8d85cf04f : q11EdgeS002G019082P03AtanH3 = N3.frac (143604483302098558759201740460244514908891705531599) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G019082P03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G019082P03AtanH3_exact : hsum (-q11EdgeS002G019082P03AtanDown ^ 2) 3 3 = q11EdgeS002G019082P03AtanH3 := by
  have hBridge1 : q11EdgeS002G019082P03AtanDown = N3.frac (108352145477) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (108352145477 : Int) * (108352145477 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11740187429468971557529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G019082P03AtanDown * q11EdgeS002G019082P03AtanDown) = N3.frac (11740187429468971557529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G019082P03AtanDown ^ 2) = (q11EdgeS002G019082P03AtanDown * q11EdgeS002G019082P03AtanDown) := pow_two q11EdgeS002G019082P03AtanDown
  have hBridge8 : (q11EdgeS002G019082P03AtanDown ^ 2) = N3.frac (11740187429468971557529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G019082P03AtanDown ^ 2)) = N3.frac (-11740187429468971557529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11740187429468971557529) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G019082P03AtanH3 = N3.frac (143604483302098558759201740460244514908891705531599) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_67fbb9e8d85cf04f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G019082P03AtanH4 = N3.frac (13192522328895700177750175) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_107cf330ad2f2a75
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-11740187429468971557529 : Int) * (13192522328895700177750175 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-154882684808690020423293996952500576720802317575 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G019082P03AtanDown ^ 2)) * q11EdgeS002G019082P03AtanH4) = N3.frac (-154882684808690020423293996952500576720802317575) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-154882684808690020423293996952500576720802317575 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (143604483302098558759201740460244514908891705531599 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G019082P03AtanDown ^ 2)) * q11EdgeS002G019082P03AtanH4)) = N3.frac (143604483302098558759201740460244514908891705531599) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (143604483302098558759201740460244514908891705531599 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (143604483302098558759201740460244514908891705531599 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G019082P03AtanDown ^ 2)) * q11EdgeS002G019082P03AtanH4)) = q11EdgeS002G019082P03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G019082P03AtanDown ^ 2) 3 2 q11EdgeS002G019082P03AtanH4 q11EdgeS002G019082P03AtanH3 q11EdgeS002G019082P03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_52fa8c2c70b6e142 : q11EdgeS002G019082P03AtanH2 = N3.frac (1215995298143026918765894515287033269998026630689476686244556526456006210413) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G019082P03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G019082P03AtanH2_exact : hsum (-q11EdgeS002G019082P03AtanDown ^ 2) 2 4 = q11EdgeS002G019082P03AtanH2 := by
  have hBridge1 : q11EdgeS002G019082P03AtanDown = N3.frac (108352145477) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (108352145477 : Int) * (108352145477 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11740187429468971557529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G019082P03AtanDown * q11EdgeS002G019082P03AtanDown) = N3.frac (11740187429468971557529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G019082P03AtanDown ^ 2) = (q11EdgeS002G019082P03AtanDown * q11EdgeS002G019082P03AtanDown) := pow_two q11EdgeS002G019082P03AtanDown
  have hBridge8 : (q11EdgeS002G019082P03AtanDown ^ 2) = N3.frac (11740187429468971557529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G019082P03AtanDown ^ 2)) = N3.frac (-11740187429468971557529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11740187429468971557529) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G019082P03AtanH2 = N3.frac (1215995298143026918765894515287033269998026630689476686244556526456006210413) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_52fa8c2c70b6e142
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G019082P03AtanH3 = N3.frac (143604483302098558759201740460244514908891705531599) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_67fbb9e8d85cf04f
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-11740187429468971557529 : Int) * (143604483302098558759201740460244514908891705531599 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-1685943549678684327066130545561852294083941969065450346743314207955858871 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G019082P03AtanDown ^ 2)) * q11EdgeS002G019082P03AtanH3) = N3.frac (-1685943549678684327066130545561852294083941969065450346743314207955858871) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-1685943549678684327066130545561852294083941969065450346743314207955858871 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1215995298143026918765894515287033269998026630689476686244556526456006210413 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G019082P03AtanDown ^ 2)) * q11EdgeS002G019082P03AtanH3)) = N3.frac (1215995298143026918765894515287033269998026630689476686244556526456006210413) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1215995298143026918765894515287033269998026630689476686244556526456006210413 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1215995298143026918765894515287033269998026630689476686244556526456006210413 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G019082P03AtanDown ^ 2)) * q11EdgeS002G019082P03AtanH3)) = q11EdgeS002G019082P03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G019082P03AtanDown ^ 2) 2 3 q11EdgeS002G019082P03AtanH3 q11EdgeS002G019082P03AtanH2 q11EdgeS002G019082P03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_6bae6aabe3917a41 : q11EdgeS002G019082P03AtanH1 = N3.frac (2452789013775099006281628035588015600733629049724377512958645273330387029919593248451349928903395803) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G019082P03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G019082P03AtanH1_exact : hsum (-q11EdgeS002G019082P03AtanDown ^ 2) 1 5 = q11EdgeS002G019082P03AtanH1 := by
  have hBridge1 : q11EdgeS002G019082P03AtanDown = N3.frac (108352145477) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (108352145477 : Int) * (108352145477 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11740187429468971557529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G019082P03AtanDown * q11EdgeS002G019082P03AtanDown) = N3.frac (11740187429468971557529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G019082P03AtanDown ^ 2) = (q11EdgeS002G019082P03AtanDown * q11EdgeS002G019082P03AtanDown) := pow_two q11EdgeS002G019082P03AtanDown
  have hBridge8 : (q11EdgeS002G019082P03AtanDown ^ 2) = N3.frac (11740187429468971557529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G019082P03AtanDown ^ 2)) = N3.frac (-11740187429468971557529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11740187429468971557529) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G019082P03AtanH1 = N3.frac (2452789013775099006281628035588015600733629049724377512958645273330387029919593248451349928903395803) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_6bae6aabe3917a41
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G019082P03AtanH2 = N3.frac (1215995298143026918765894515287033269998026630689476686244556526456006210413) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_52fa8c2c70b6e142
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-11740187429468971557529 : Int) * (1215995298143026918765894515287033269998026630689476686244556526456006210413 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-14276012713552138884622035037817091632494673597556436330187783704276753357046586825171281508349477 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G019082P03AtanDown ^ 2)) * q11EdgeS002G019082P03AtanH2) = N3.frac (-14276012713552138884622035037817091632494673597556436330187783704276753357046586825171281508349477) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-14276012713552138884622035037817091632494673597556436330187783704276753357046586825171281508349477 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2452789013775099006281628035588015600733629049724377512958645273330387029919593248451349928903395803 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G019082P03AtanDown ^ 2)) * q11EdgeS002G019082P03AtanH2)) = N3.frac (2452789013775099006281628035588015600733629049724377512958645273330387029919593248451349928903395803) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2452789013775099006281628035588015600733629049724377512958645273330387029919593248451349928903395803 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2452789013775099006281628035588015600733629049724377512958645273330387029919593248451349928903395803 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G019082P03AtanDown ^ 2)) * q11EdgeS002G019082P03AtanH2)) = q11EdgeS002G019082P03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G019082P03AtanDown ^ 2) 1 4 q11EdgeS002G019082P03AtanH2 q11EdgeS002G019082P03AtanH1 q11EdgeS002G019082P03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_4dbcfed49a3937db : q11EdgeS002G019082P03AtanH0 = N3.frac (8918699624824476249686901841476279683918974192888493718555249537068108132261188518325033564992925512520272101453859992897053) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G019082P03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G019082P03AtanH0_exact : hsum (-q11EdgeS002G019082P03AtanDown ^ 2) 0 6 = q11EdgeS002G019082P03AtanH0 := by
  have hBridge1 : q11EdgeS002G019082P03AtanDown = N3.frac (108352145477) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (108352145477 : Int) * (108352145477 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11740187429468971557529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G019082P03AtanDown * q11EdgeS002G019082P03AtanDown) = N3.frac (11740187429468971557529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G019082P03AtanDown ^ 2) = (q11EdgeS002G019082P03AtanDown * q11EdgeS002G019082P03AtanDown) := pow_two q11EdgeS002G019082P03AtanDown
  have hBridge8 : (q11EdgeS002G019082P03AtanDown ^ 2) = N3.frac (11740187429468971557529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G019082P03AtanDown ^ 2)) = N3.frac (-11740187429468971557529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11740187429468971557529) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G019082P03AtanH0 = N3.frac (8918699624824476249686901841476279683918974192888493718555249537068108132261188518325033564992925512520272101453859992897053) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_4dbcfed49a3937db
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G019082P03AtanH1 = N3.frac (2452789013775099006281628035588015600733629049724377512958645273330387029919593248451349928903395803) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_6bae6aabe3917a41
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-11740187429468971557529 : Int) * (2452789013775099006281628035588015600733629049724377512958645273330387029919593248451349928903395803 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-28796202746662013470858089514156460633456379264765753402985133345235878027166221066687584122752073405132389431710071650787 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G019082P03AtanDown ^ 2)) * q11EdgeS002G019082P03AtanH1) = N3.frac (-28796202746662013470858089514156460633456379264765753402985133345235878027166221066687584122752073405132389431710071650787) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-28796202746662013470858089514156460633456379264765753402985133345235878027166221066687584122752073405132389431710071650787 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8918699624824476249686901841476279683918974192888493718555249537068108132261188518325033564992925512520272101453859992897053 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G019082P03AtanDown ^ 2)) * q11EdgeS002G019082P03AtanH1)) = N3.frac (8918699624824476249686901841476279683918974192888493718555249537068108132261188518325033564992925512520272101453859992897053) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8918699624824476249686901841476279683918974192888493718555249537068108132261188518325033564992925512520272101453859992897053 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8918699624824476249686901841476279683918974192888493718555249537068108132261188518325033564992925512520272101453859992897053 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G019082P03AtanDown ^ 2)) * q11EdgeS002G019082P03AtanH1)) = q11EdgeS002G019082P03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G019082P03AtanDown ^ 2) 0 5 q11EdgeS002G019082P03AtanH1 q11EdgeS002G019082P03AtanH0 q11EdgeS002G019082P03AtanH1_exact hBridge33
theorem q11EdgeS002G019082P03AtanP0_exact : (q11EdgeS002G019082P03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G019082P03AtanP0 := by
  have hBridge1 : q11EdgeS002G019082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G019082P03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_fb8dd8ac4b92c5cc : q11EdgeS002G019082P03AtanP1 = N3.frac (11740187429468971557529) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G019082P03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G019082P03AtanP1_exact : (q11EdgeS002G019082P03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G019082P03AtanP1 := by
  have hBridge1 : q11EdgeS002G019082P03AtanP1 = N3.frac (11740187429468971557529) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_fb8dd8ac4b92c5cc
  have hBridge2 : q11EdgeS002G019082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G019082P03AtanDown = N3.frac (108352145477) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (108352145477 : Int) * (108352145477 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11740187429468971557529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G019082P03AtanDown * q11EdgeS002G019082P03AtanDown) = N3.frac (11740187429468971557529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G019082P03AtanDown ^ 2) = (q11EdgeS002G019082P03AtanDown * q11EdgeS002G019082P03AtanDown) := pow_two q11EdgeS002G019082P03AtanDown
  have hBridge10 : (q11EdgeS002G019082P03AtanDown ^ 2) = N3.frac (11740187429468971557529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (11740187429468971557529 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11740187429468971557529 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G019082P03AtanP0 * (q11EdgeS002G019082P03AtanDown ^ 2)) = N3.frac (11740187429468971557529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (11740187429468971557529 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (11740187429468971557529 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G019082P03AtanP0 * (q11EdgeS002G019082P03AtanDown ^ 2)) = q11EdgeS002G019082P03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G019082P03AtanDown ^ 2) 0 q11EdgeS002G019082P03AtanP0 q11EdgeS002G019082P03AtanP1 q11EdgeS002G019082P03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_1845eba6a8309cee : q11EdgeS002G019082P03AtanP2 = N3.frac (137832000879061258009740966527653176156585841) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G019082P03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G019082P03AtanP2_exact : (q11EdgeS002G019082P03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G019082P03AtanP2 := by
  have hBridge1 : q11EdgeS002G019082P03AtanP2 = N3.frac (137832000879061258009740966527653176156585841) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_1845eba6a8309cee
  have hBridge2 : q11EdgeS002G019082P03AtanP1 = N3.frac (11740187429468971557529) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_fb8dd8ac4b92c5cc
  have hBridge3 : q11EdgeS002G019082P03AtanDown = N3.frac (108352145477) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (108352145477 : Int) * (108352145477 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11740187429468971557529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G019082P03AtanDown * q11EdgeS002G019082P03AtanDown) = N3.frac (11740187429468971557529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G019082P03AtanDown ^ 2) = (q11EdgeS002G019082P03AtanDown * q11EdgeS002G019082P03AtanDown) := pow_two q11EdgeS002G019082P03AtanDown
  have hBridge10 : (q11EdgeS002G019082P03AtanDown ^ 2) = N3.frac (11740187429468971557529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (11740187429468971557529 : Int) * (11740187429468971557529 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (137832000879061258009740966527653176156585841 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G019082P03AtanP1 * (q11EdgeS002G019082P03AtanDown ^ 2)) = N3.frac (137832000879061258009740966527653176156585841) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (137832000879061258009740966527653176156585841 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (137832000879061258009740966527653176156585841 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G019082P03AtanP1 * (q11EdgeS002G019082P03AtanDown ^ 2)) = q11EdgeS002G019082P03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G019082P03AtanDown ^ 2) 1 q11EdgeS002G019082P03AtanP1 q11EdgeS002G019082P03AtanP2 q11EdgeS002G019082P03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_820e0ef35e477d8d : q11EdgeS002G019082P03AtanP3 = N3.frac (1618173524098911218736478310106493947311782990938870656844758346889) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G019082P03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G019082P03AtanP3_exact : (q11EdgeS002G019082P03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G019082P03AtanP3 := by
  have hBridge1 : q11EdgeS002G019082P03AtanP3 = N3.frac (1618173524098911218736478310106493947311782990938870656844758346889) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_820e0ef35e477d8d
  have hBridge2 : q11EdgeS002G019082P03AtanP2 = N3.frac (137832000879061258009740966527653176156585841) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_1845eba6a8309cee
  have hBridge3 : q11EdgeS002G019082P03AtanDown = N3.frac (108352145477) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (108352145477 : Int) * (108352145477 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11740187429468971557529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G019082P03AtanDown * q11EdgeS002G019082P03AtanDown) = N3.frac (11740187429468971557529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G019082P03AtanDown ^ 2) = (q11EdgeS002G019082P03AtanDown * q11EdgeS002G019082P03AtanDown) := pow_two q11EdgeS002G019082P03AtanDown
  have hBridge10 : (q11EdgeS002G019082P03AtanDown ^ 2) = N3.frac (11740187429468971557529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (137832000879061258009740966527653176156585841 : Int) * (11740187429468971557529 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (1618173524098911218736478310106493947311782990938870656844758346889 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G019082P03AtanP2 * (q11EdgeS002G019082P03AtanDown ^ 2)) = N3.frac (1618173524098911218736478310106493947311782990938870656844758346889) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1618173524098911218736478310106493947311782990938870656844758346889 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (1618173524098911218736478310106493947311782990938870656844758346889 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G019082P03AtanP2 * (q11EdgeS002G019082P03AtanDown ^ 2)) = q11EdgeS002G019082P03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G019082P03AtanDown ^ 2) 2 q11EdgeS002G019082P03AtanP2 q11EdgeS002G019082P03AtanP3 q11EdgeS002G019082P03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_77075dd644b0a439 : q11EdgeS002G019082P03AtanP4 = N3.frac (18997660466325543400745929130547361731993351342124768324780457014657820665081157601677281) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G019082P03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G019082P03AtanP4_exact : (q11EdgeS002G019082P03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G019082P03AtanP4 := by
  have hBridge1 : q11EdgeS002G019082P03AtanP4 = N3.frac (18997660466325543400745929130547361731993351342124768324780457014657820665081157601677281) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_77075dd644b0a439
  have hBridge2 : q11EdgeS002G019082P03AtanP3 = N3.frac (1618173524098911218736478310106493947311782990938870656844758346889) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_820e0ef35e477d8d
  have hBridge3 : q11EdgeS002G019082P03AtanDown = N3.frac (108352145477) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (108352145477 : Int) * (108352145477 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11740187429468971557529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G019082P03AtanDown * q11EdgeS002G019082P03AtanDown) = N3.frac (11740187429468971557529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G019082P03AtanDown ^ 2) = (q11EdgeS002G019082P03AtanDown * q11EdgeS002G019082P03AtanDown) := pow_two q11EdgeS002G019082P03AtanDown
  have hBridge10 : (q11EdgeS002G019082P03AtanDown ^ 2) = N3.frac (11740187429468971557529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1618173524098911218736478310106493947311782990938870656844758346889 : Int) * (11740187429468971557529 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (18997660466325543400745929130547361731993351342124768324780457014657820665081157601677281 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G019082P03AtanP3 * (q11EdgeS002G019082P03AtanDown ^ 2)) = N3.frac (18997660466325543400745929130547361731993351342124768324780457014657820665081157601677281) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (18997660466325543400745929130547361731993351342124768324780457014657820665081157601677281 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (18997660466325543400745929130547361731993351342124768324780457014657820665081157601677281 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G019082P03AtanP3 * (q11EdgeS002G019082P03AtanDown ^ 2)) = q11EdgeS002G019082P03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G019082P03AtanDown ^ 2) 3 q11EdgeS002G019082P03AtanP3 q11EdgeS002G019082P03AtanP4 q11EdgeS002G019082P03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_0593d9510d2607d5 : q11EdgeS002G019082P03AtanP5 = N3.frac (223036094596074784873331064945582141899823059542148176284913685777881189961866737480263276854749461653383798649) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G019082P03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G019082P03AtanP5_exact : (q11EdgeS002G019082P03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G019082P03AtanP5 := by
  have hBridge1 : q11EdgeS002G019082P03AtanP5 = N3.frac (223036094596074784873331064945582141899823059542148176284913685777881189961866737480263276854749461653383798649) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_0593d9510d2607d5
  have hBridge2 : q11EdgeS002G019082P03AtanP4 = N3.frac (18997660466325543400745929130547361731993351342124768324780457014657820665081157601677281) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_77075dd644b0a439
  have hBridge3 : q11EdgeS002G019082P03AtanDown = N3.frac (108352145477) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (108352145477 : Int) * (108352145477 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11740187429468971557529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G019082P03AtanDown * q11EdgeS002G019082P03AtanDown) = N3.frac (11740187429468971557529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G019082P03AtanDown ^ 2) = (q11EdgeS002G019082P03AtanDown * q11EdgeS002G019082P03AtanDown) := pow_two q11EdgeS002G019082P03AtanDown
  have hBridge10 : (q11EdgeS002G019082P03AtanDown ^ 2) = N3.frac (11740187429468971557529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (18997660466325543400745929130547361731993351342124768324780457014657820665081157601677281 : Int) * (11740187429468971557529 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (223036094596074784873331064945582141899823059542148176284913685777881189961866737480263276854749461653383798649 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G019082P03AtanP4 * (q11EdgeS002G019082P03AtanDown ^ 2)) = N3.frac (223036094596074784873331064945582141899823059542148176284913685777881189961866737480263276854749461653383798649) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (223036094596074784873331064945582141899823059542148176284913685777881189961866737480263276854749461653383798649 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (223036094596074784873331064945582141899823059542148176284913685777881189961866737480263276854749461653383798649 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G019082P03AtanP4 * (q11EdgeS002G019082P03AtanDown ^ 2)) = q11EdgeS002G019082P03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G019082P03AtanDown ^ 2) 4 q11EdgeS002G019082P03AtanP4 q11EdgeS002G019082P03AtanP5 q11EdgeS002G019082P03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_614122ecacd1ded0 : q11EdgeS002G019082P03AtanP6 = N3.frac (2618485554094689606781667298021115709921186771675414426198410911974379664730449898332958622532933118491127219543918643006636055978321) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS002G019082P03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G019082P03AtanP6_exact : (q11EdgeS002G019082P03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G019082P03AtanP6 := by
  have hBridge1 : q11EdgeS002G019082P03AtanP6 = N3.frac (2618485554094689606781667298021115709921186771675414426198410911974379664730449898332958622532933118491127219543918643006636055978321) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_614122ecacd1ded0
  have hBridge2 : q11EdgeS002G019082P03AtanP5 = N3.frac (223036094596074784873331064945582141899823059542148176284913685777881189961866737480263276854749461653383798649) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_0593d9510d2607d5
  have hBridge3 : q11EdgeS002G019082P03AtanDown = N3.frac (108352145477) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (108352145477 : Int) * (108352145477 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11740187429468971557529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G019082P03AtanDown * q11EdgeS002G019082P03AtanDown) = N3.frac (11740187429468971557529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G019082P03AtanDown ^ 2) = (q11EdgeS002G019082P03AtanDown * q11EdgeS002G019082P03AtanDown) := pow_two q11EdgeS002G019082P03AtanDown
  have hBridge10 : (q11EdgeS002G019082P03AtanDown ^ 2) = N3.frac (11740187429468971557529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (223036094596074784873331064945582141899823059542148176284913685777881189961866737480263276854749461653383798649 : Int) * (11740187429468971557529 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (2618485554094689606781667298021115709921186771675414426198410911974379664730449898332958622532933118491127219543918643006636055978321 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G019082P03AtanP5 * (q11EdgeS002G019082P03AtanDown ^ 2)) = N3.frac (2618485554094689606781667298021115709921186771675414426198410911974379664730449898332958622532933118491127219543918643006636055978321) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2618485554094689606781667298021115709921186771675414426198410911974379664730449898332958622532933118491127219543918643006636055978321 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (2618485554094689606781667298021115709921186771675414426198410911974379664730449898332958622532933118491127219543918643006636055978321 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G019082P03AtanP5 * (q11EdgeS002G019082P03AtanDown ^ 2)) = q11EdgeS002G019082P03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G019082P03AtanDown ^ 2) 5 q11EdgeS002G019082P03AtanP5 q11EdgeS002G019082P03AtanP6 q11EdgeS002G019082P03AtanP5_exact hBridge19
def q11EdgeS002G019082P03AtanSeries : QI := ⟨((15187351975061247551010570118741511258650670651413109997222113617231315877807126040740921481734209575388713272075453877246186026671567198532508164566924051147523 : Rat) / (45045 * 2 ^ 520)), ((15187351975203832883856422755779953974152806783939836868348190445756203385918910183247294674152623283666904161519732636292464146729348765285175038287718806656253 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS002G019082P03AtanShifted : QI := ⟨((15187351975061247551010570118741511258650670651413109997222113617231315877807126040740921481734209575388713272075453877246186026671567198532508164566924051147523 : Rat) / (45045 * 2 ^ 520)), ((15187351975203832883856422755779953974152806783939836868348190445756203385918910183247294674152623283666904161519732636292464146729348765285175038287718806656253 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS002G019082P03AtanPositive : QI := ⟨((4342598845432626865474260955115240603438941242963314082246574439315308736128709164001654076156634283276711125058279331721316165000337441472069118686194660759844502104388186807 : Rat) / (859165191650390625 * 2 ^ 520)), ((4342598845435346464885632465879169989616586648470655090715313588623747523370210364845539596598810763578526971253085751286872860956078459860404771487601766130558184140996562249 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS002G019082P03AtanValue : QI := ⟨((809552698093 : Rat) / 549755813888), ((404776349047 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_b34c31af2e2e88e0 : q11EdgeS002G019082P03AtanSeries.lo = N3.frac (15187351975061247551010570118741511258650670651413109997222113617231315877807126040740921481734209575388713272075453877246186026671567198532508164566924051147523) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G019082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e2e6d044a57ec7d7 : q11EdgeS002G019082P03AtanSeries.hi = N3.frac (15187351975203832883856422755779953974152806783939836868348190445756203385918910183247294674152623283666904161519732636292464146729348765285175038287718806656253) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G019082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G019082P03AtanSeries_exact : atser q11EdgeS002G019082P03AtanRatio = q11EdgeS002G019082P03AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G019082P03AtanRatio q11EdgeS002G019082P03AtanDown q11EdgeS002G019082P03AtanUp q11EdgeS002G019082P03AtanH0 q11EdgeS002G019082P03AtanP6 q11EdgeS002G019082P03AtanSeries
    q11EdgeS002G019082P03AtanDown_exact q11EdgeS002G019082P03AtanUp_exact q11EdgeS002G019082P03AtanH0_exact q11EdgeS002G019082P03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G019082P03AtanDown = N3.frac (108352145477) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G019082P03AtanUp = N3.frac (54176072739) (549755813888) := rfl
  have hBridge6 : q11EdgeS002G019082P03AtanH0 = N3.frac (8918699624824476249686901841476279683918974192888493718555249537068108132261188518325033564992925512520272101453859992897053) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_4dbcfed49a3937db
  have hBridge7 : q11EdgeS002G019082P03AtanP6 = N3.frac (2618485554094689606781667298021115709921186771675414426198410911974379664730449898332958622532933118491127219543918643006636055978321) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_614122ecacd1ded0
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (108352145477 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 108352145477 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G019082P03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (108352145477 : Int) * (8918699624824476249686901841476279683918974192888493718555249537068108132261188518325033564992925512520272101453859992897053 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (966360239214646971196406564029057048756728269228462730232299092102440556403931055298476117205021399608421307648353141153571673340579281 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G019082P03AtanDown * q11EdgeS002G019082P03AtanH0) = N3.frac (966360239214646971196406564029057048756728269228462730232299092102440556403931055298476117205021399608421307648353141153571673340579281) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (108352145477 : Int) * (2618485554094689606781667298021115709921186771675414426198410911974379664730449898332958622532933118491127219543918643006636055978321 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (283718527686690761307167140851797443619230561289062486931714699200472226729704193375832592452509899478261895225737190397707458613756552550204117 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G019082P03AtanDown * q11EdgeS002G019082P03AtanP6) = N3.frac (283718527686690761307167140851797443619230561289062486931714699200472226729704193375832592452509899478261895225737190397707458613756552550204117) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (283718527686690761307167140851797443619230561289062486931714699200472226729704193375832592452509899478261895225737190397707458613756552550204117 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (283718527686690761307167140851797443619230561289062486931714699200472226729704193375832592452509899478261895225737190397707458613756552550204117 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G019082P03AtanDown * q11EdgeS002G019082P03AtanP6) / (13 : Rat)) = N3.frac (283718527686690761307167140851797443619230561289062486931714699200472226729704193375832592452509899478261895225737190397707458613756552550204117) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((966360239214646971196406564029057048756728269228462730232299092102440556403931055298476117205021399608421307648353141153571673340579281 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (283718527686690761307167140851797443619230561289062486931714699200472226729704193375832592452509899478261895225737190397707458613756552550204117 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (15187351975061247551010570118741511258650670651413109997222113617231315877807126040740921481734209575388713272075453877246186026671567198532508164566924051147523 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G019082P03AtanDown * q11EdgeS002G019082P03AtanH0) - ((q11EdgeS002G019082P03AtanDown * q11EdgeS002G019082P03AtanP6) / (13 : Rat))) = N3.frac (15187351975061247551010570118741511258650670651413109997222113617231315877807126040740921481734209575388713272075453877246186026671567198532508164566924051147523) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((966360239214646971196406564029057048756728269228462730232299092102440556403931055298476117205021399608421307648353141153571673340579281 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (283718527686690761307167140851797443619230561289062486931714699200472226729704193375832592452509899478261895225737190397707458613756552550204117 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (15187351975063213720407438885717369926936773607697391265011846820265752660672585313272158331794304095254409165678838232180100385401023311220701497476096965678333 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G019082P03AtanDown * q11EdgeS002G019082P03AtanH0) + ((q11EdgeS002G019082P03AtanDown * q11EdgeS002G019082P03AtanP6) / (13 : Rat))) = N3.frac (15187351975063213720407438885717369926936773607697391265011846820265752660672585313272158331794304095254409165678838232180100385401023311220701497476096965678333) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((54176072739 : Int) * 1099511627776 - (108352145477 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS002G019082P03AtanUp - q11EdgeS002G019082P03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((15187351975063213720407438885717369926936773607697391265011846820265752660672585313272158331794304095254409165678838232180100385401023311220701497476096965678333 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (15187351975203832883856422755779953974152806783939836868348190445756203385918910183247294674152623283666904161519732636292464146729348765285175038287718806656253 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G019082P03AtanDown * q11EdgeS002G019082P03AtanH0) + ((q11EdgeS002G019082P03AtanDown * q11EdgeS002G019082P03AtanP6) / (13 : Rat))) + (q11EdgeS002G019082P03AtanUp - q11EdgeS002G019082P03AtanDown)) = N3.frac (15187351975203832883856422755779953974152806783939836868348190445756203385918910183247294674152623283666904161519732636292464146729348765285175038287718806656253) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G019082P03AtanSeries.lo = N3.frac (15187351975061247551010570118741511258650670651413109997222113617231315877807126040740921481734209575388713272075453877246186026671567198532508164566924051147523) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b34c31af2e2e88e0
  have hBridge52 : q11EdgeS002G019082P03AtanSeries.hi = N3.frac (15187351975203832883856422755779953974152806783939836868348190445756203385918910183247294674152623283666904161519732636292464146729348765285175038287718806656253) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e2e6d044a57ec7d7
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (15187351975061247551010570118741511258650670651413109997222113617231315877807126040740921481734209575388713272075453877246186026671567198532508164566924051147523 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (15187351975061247551010570118741511258650670651413109997222113617231315877807126040740921481734209575388713272075453877246186026671567198532508164566924051147523 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G019082P03AtanDown * q11EdgeS002G019082P03AtanH0) - ((q11EdgeS002G019082P03AtanDown * q11EdgeS002G019082P03AtanP6) / (13 : Rat))) = q11EdgeS002G019082P03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (15187351975203832883856422755779953974152806783939836868348190445756203385918910183247294674152623283666904161519732636292464146729348765285175038287718806656253 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (15187351975203832883856422755779953974152806783939836868348190445756203385918910183247294674152623283666904161519732636292464146729348765285175038287718806656253 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G019082P03AtanDown * q11EdgeS002G019082P03AtanH0) + ((q11EdgeS002G019082P03AtanDown * q11EdgeS002G019082P03AtanP6) / (13 : Rat))) + (q11EdgeS002G019082P03AtanUp - q11EdgeS002G019082P03AtanDown)) = q11EdgeS002G019082P03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_f443ac2e599def2d : q11EdgeS002G019082P03AtanShifted.lo = N3.frac (15187351975061247551010570118741511258650670651413109997222113617231315877807126040740921481734209575388713272075453877246186026671567198532508164566924051147523) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G019082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_6faba0a16d55abf1 : q11EdgeS002G019082P03AtanShifted.hi = N3.frac (15187351975203832883856422755779953974152806783939836868348190445756203385918910183247294674152623283666904161519732636292464146729348765285175038287718806656253) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G019082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G019082P03AtanShifted_exact : atanS q11EdgeS002G019082P03AtanReduced = q11EdgeS002G019082P03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G019082P03AtanReduced q11EdgeS002G019082P03AtanRatio q11EdgeS002G019082P03AtanIndex q11EdgeS002G019082P03AtanSeries q11EdgeS002G019082P03AtanShifted
    q11EdgeS002G019082P03AtanIndex_exact q11EdgeS002G019082P03AtanRatio_exact q11EdgeS002G019082P03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G019082P03AtanSeries.lo = N3.frac (15187351975061247551010570118741511258650670651413109997222113617231315877807126040740921481734209575388713272075453877246186026671567198532508164566924051147523) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b34c31af2e2e88e0
  have hBridge5 : q11EdgeS002G019082P03AtanSeries.hi = N3.frac (15187351975203832883856422755779953974152806783939836868348190445756203385918910183247294674152623283666904161519732636292464146729348765285175038287718806656253) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e2e6d044a57ec7d7
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (15187351975061247551010570118741511258650670651413109997222113617231315877807126040740921481734209575388713272075453877246186026671567198532508164566924051147523 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (15187351975061247551010570118741511258650670651413109997222113617231315877807126040740921481734209575388713272075453877246186026671567198532508164566924051147523 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G019082P03AtanSeries.lo) = N3.frac (15187351975061247551010570118741511258650670651413109997222113617231315877807126040740921481734209575388713272075453877246186026671567198532508164566924051147523) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (15187351975203832883856422755779953974152806783939836868348190445756203385918910183247294674152623283666904161519732636292464146729348765285175038287718806656253 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (15187351975203832883856422755779953974152806783939836868348190445756203385918910183247294674152623283666904161519732636292464146729348765285175038287718806656253 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G019082P03AtanSeries.hi) = N3.frac (15187351975203832883856422755779953974152806783939836868348190445756203385918910183247294674152623283666904161519732636292464146729348765285175038287718806656253) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G019082P03AtanShifted.lo = N3.frac (15187351975061247551010570118741511258650670651413109997222113617231315877807126040740921481734209575388713272075453877246186026671567198532508164566924051147523) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f443ac2e599def2d
  have hBridge17 : q11EdgeS002G019082P03AtanShifted.hi = N3.frac (15187351975203832883856422755779953974152806783939836868348190445756203385918910183247294674152623283666904161519732636292464146729348765285175038287718806656253) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6faba0a16d55abf1
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (15187351975061247551010570118741511258650670651413109997222113617231315877807126040740921481734209575388713272075453877246186026671567198532508164566924051147523 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (15187351975061247551010570118741511258650670651413109997222113617231315877807126040740921481734209575388713272075453877246186026671567198532508164566924051147523 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G019082P03AtanSeries.lo) = q11EdgeS002G019082P03AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (15187351975203832883856422755779953974152806783939836868348190445756203385918910183247294674152623283666904161519732636292464146729348765285175038287718806656253 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (15187351975203832883856422755779953974152806783939836868348190445756203385918910183247294674152623283666904161519732636292464146729348765285175038287718806656253 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G019082P03AtanSeries.hi) = q11EdgeS002G019082P03AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G019082P03AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_16bab88b4bbafbd0 : q11EdgeS002G019082P03AtanPositive.lo = N3.frac (4342598845432626865474260955115240603438941242963314082246574439315308736128709164001654076156634283276711125058279331721316165000337441472069118686194660759844502104388186807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G019082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_959c00486f87b54d : q11EdgeS002G019082P03AtanPositive.hi = N3.frac (4342598845435346464885632465879169989616586648470655090715313588623747523370210364845539596598810763578526971253085751286872860956078459860404771487601766130558184140996562249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G019082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G019082P03AtanPositive_exact : atanP q11EdgeS002G019082P03AtanMagnitude = q11EdgeS002G019082P03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G019082P03AtanMagnitude q11EdgeS002G019082P03AtanReduced q11EdgeS002G019082P03AtanShifted q11EdgeS002G019082P03AtanPositive
    q11EdgeS002G019082P03AtanReduced_exact q11EdgeS002G019082P03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G019082P03AtanMagnitude = N3.frac (555271124732390319399) (54719582918750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (54719582918750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 54719582918749999999 rfl
  have hInt7 : (1 : Int) * 54719582918750000000 < (555271124732390319399 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 500551541813640319398 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G019082P03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G019082P03AtanShifted.lo = N3.frac (15187351975061247551010570118741511258650670651413109997222113617231315877807126040740921481734209575388713272075453877246186026671567198532508164566924051147523) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f443ac2e599def2d
  have hBridge24 : q11EdgeS002G019082P03AtanShifted.hi = N3.frac (15187351975203832883856422755779953974152806783939836868348190445756203385918910183247294674152623283666904161519732636292464146729348765285175038287718806656253) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6faba0a16d55abf1
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (15187351975203832883856422755779953974152806783939836868348190445756203385918910183247294674152623283666904161519732636292464146729348765285175038287718806656253 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4342598845432626865474260955115240603438941242963314082246574439315308736128709164001654076156634283276711125058279331721316165000337441472069118686194660759844502104388186807 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G019082P03AtanShifted.hi) = N3.frac (4342598845432626865474260955115240603438941242963314082246574439315308736128709164001654076156634283276711125058279331721316165000337441472069118686194660759844502104388186807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (15187351975061247551010570118741511258650670651413109997222113617231315877807126040740921481734209575388713272075453877246186026671567198532508164566924051147523 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4342598845435346464885632465879169989616586648470655090715313588623747523370210364845539596598810763578526971253085751286872860956078459860404771487601766130558184140996562249 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G019082P03AtanShifted.lo) = N3.frac (4342598845435346464885632465879169989616586648470655090715313588623747523370210364845539596598810763578526971253085751286872860956078459860404771487601766130558184140996562249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G019082P03AtanPositive.lo = N3.frac (4342598845432626865474260955115240603438941242963314082246574439315308736128709164001654076156634283276711125058279331721316165000337441472069118686194660759844502104388186807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_16bab88b4bbafbd0
  have hBridge46 : q11EdgeS002G019082P03AtanPositive.hi = N3.frac (4342598845435346464885632465879169989616586648470655090715313588623747523370210364845539596598810763578526971253085751286872860956078459860404771487601766130558184140996562249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_959c00486f87b54d
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4342598845432626865474260955115240603438941242963314082246574439315308736128709164001654076156634283276711125058279331721316165000337441472069118686194660759844502104388186807 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4342598845432626865474260955115240603438941242963314082246574439315308736128709164001654076156634283276711125058279331721316165000337441472069118686194660759844502104388186807 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G019082P03AtanShifted.hi) = q11EdgeS002G019082P03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4342598845435346464885632465879169989616586648470655090715313588623747523370210364845539596598810763578526971253085751286872860956078459860404771487601766130558184140996562249 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4342598845435346464885632465879169989616586648470655090715313588623747523370210364845539596598810763578526971253085751286872860956078459860404771487601766130558184140996562249 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G019082P03AtanShifted.lo) = q11EdgeS002G019082P03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G019082P03AtanValue_exact : atanI q11EdgeS002G019082P03AtanArgument = q11EdgeS002G019082P03AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G019082P03AtanArgument q11EdgeS002G019082P03AtanMagnitude q11EdgeS002G019082P03AtanPositive q11EdgeS002G019082P03AtanValue
    q11EdgeS002G019082P03AtanMagnitude_exact q11EdgeS002G019082P03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G019082P03AtanArgument = N3.frac (555271124732390319399) (54719582918750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (54719582918750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 54719582918749999999 rfl
  have hInt7 : (0 : Int) * 54719582918750000000 ≤ (555271124732390319399 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 555271124732390319399 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G019082P03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G019082P03AtanPositive.lo = N3.frac (4342598845432626865474260955115240603438941242963314082246574439315308736128709164001654076156634283276711125058279331721316165000337441472069118686194660759844502104388186807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_16bab88b4bbafbd0
  have hBridge10 : q11EdgeS002G019082P03AtanPositive.hi = N3.frac (4342598845435346464885632465879169989616586648470655090715313588623747523370210364845539596598810763578526971253085751286872860956078459860404771487601766130558184140996562249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_959c00486f87b54d
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1619105396186 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4342598845432626865474260955115240603438941242963314082246574439315308736128709164001654076156634283276711125058279331721316165000337441472069118686194660759844502104388186807 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 150748901371949999082971295587211875567317925229953638729727306614512375333610593289646948363027716849532519118505761820699381163026389588484593184731183040112748749737951232 rfl
  have hInt13 : (4342598845432626865474260955115240603438941242963314082246574439315308736128709164001654076156634283276711125058279331721316165000337441472069118686194660759844502104388186807 : Int) * 1099511627776 < ((1619105396186 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2798248697281684211611911302284772200664654894050243430115769886903294561847360713204691077813379338327701294612013106151504445259161761013259077320537655359887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS002G019082P03AtanPositive.lo) = N3.frac (1619105396186) 1099511627776 := root129_rdn_cert (1619105396186 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1619105396188 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4342598845435346464885632465879169989616586648470655090715313588623747523370210364845539596598810763578526971253085751286872860956078459860404771487601766130558184140996562249 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 191982478414057033108393359818642311639452444930539836343265766255031599871912724769694063098561479914760679127644407761618735191719942117441812085214799545878453218101428223 rfl
  have hInt17 : (4342598845435346464885632465879169989616586648470655090715313588623747523370210364845539596598810763578526971253085751286872860956078459860404771487601766130558184140996562249 : Int) * 1099511627776 ≤ (1619105396188 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2757015120239577177586489238053341764592520374349657232502231427262775337309058581724643963077845575262473134602874460210585091230468208484301858420054038854121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS002G019082P03AtanPositive.hi) = N3.frac (1619105396188) 1099511627776 := root129_rup_cert (1619105396188 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G019082P03AtanValue.lo = N3.frac (809552698093) (549755813888) := rfl
  have hBridge20 : q11EdgeS002G019082P03AtanValue.hi = N3.frac (404776349047) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1619105396186 : Int) * 549755813888 = (809552698093 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G019082P03AtanPositive.lo) = q11EdgeS002G019082P03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1619105396188 : Int) * 274877906944 = (404776349047 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G019082P03AtanPositive.hi) = q11EdgeS002G019082P03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G019082P03 : EV := ⟨⟨((-272926787959 : Rat) / 549755813888), ((-545853575911 : Rat) / 1099511627776)⟩, ⟨((1261919426057 : Rat) / 2199023255552), ((1261919426063 : Rat) / 2199023255552)⟩, ⟨((809552698093 : Rat) / 549755813888), ((404776349047 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS002G019082P03AtU_exact : edge q11EdgeS002G019082P03U q11EdgeS002G019082Y = q11EdgeS002G019082P03 := by
  refine q11Edge082_exact q11EdgeS002G019082P03U q11EdgeS002G019082Y q11EdgeS002G019082P03LogArgument q11EdgeS002G019082P03AtanArgument q11EdgeS002G019082P03LogValue q11EdgeS002G019082P03AtanValue q11EdgeS002G019082P03
    q11EdgeS002G019082P03LogArgument_exact q11EdgeS002G019082P03AtanArgument_exact q11EdgeS002G019082P03LogValue_exact q11EdgeS002G019082P03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G019082P03U = N3.frac (555271124732390319399) (314327109478340661250) := rfl
  have hBridge5 : q11EdgeS002G019082Y = N3.frac (43775666335000000) (251461687582672529) := rfl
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
  have hInt17 : 0 < (314327109478340661250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 314327109478340661249 rfl
  have hInt18 : (0 : Int) * 314327109478340661250 ≤ (555271124732390319399 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 555271124732390319399 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G019082P03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (251461687582672529 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 251461687582672528 rfl
  have hInt22 : (0 : Int) * 251461687582672529 ≤ (43775666335000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 43775666335000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G019082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G019082P03LogValue.lo = N3.frac (1261919426057) (1099511627776) := rfl
  have hBridge25 : q11EdgeS002G019082P03LogValue.hi = N3.frac (1261919426063) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1261919426057 : Int) * (2199023255552 : Int) = (1261919426057 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G019082P03LogValue.lo) = N3.frac (1261919426057) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1261919426063 : Int) * (2199023255552 : Int) = (1261919426063 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G019082P03LogValue.hi) = N3.frac (1261919426063) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G019082P03AtanValue.lo = N3.frac (809552698093) (549755813888) := rfl
  have hBridge37 : q11EdgeS002G019082P03AtanValue.hi = N3.frac (404776349047) (274877906944) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1261919426057 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-937103829495 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G019082P03LogValue.lo) - (1 : Rat)) = N3.frac (-937103829495) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (314327109478340661250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (138242524718662119466574282752000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (555271124732390319399 : Int) * (-937103829495 : Int) * (138242524718662119466574282752000 : Int) = (-104069339478943755074773817374701 : Int) * 314327109478340661250 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS002G019082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G019082P03LogValue.lo) - (1 : Rat))) = N3.frac (-104069339478943755074773817374701) (138242524718662119466574282752000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (251461687582672529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2160039448729095616665223168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (43775666335000000 : Int) * (809552698093 : Int) * (2160039448729095616665223168 : Int) = (553729824879971231236796875 : Int) * 251461687582672529 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS002G019082Y * q11EdgeS002G019082P03AtanValue.lo) = N3.frac (553729824879971231236796875) (2160039448729095616665223168) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (138242524718662119466574282752000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2160039448729095616665223168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (138242524718662119466574282752000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-104069339478943755074773817374701 : Int) * 2160039448729095616665223168 + (553729824879971231236796875 : Int) * 138242524718662119466574282752000) * (138242524718662119466574282752000 : Int) = (-68630630686625596275618817374701 : Int) * 138242524718662119466574282752000 * 2160039448729095616665223168 := rfl
  have hBridge57 : ((q11EdgeS002G019082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G019082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS002G019082Y * q11EdgeS002G019082P03AtanValue.lo)) = N3.frac (-68630630686625596275618817374701) (138242524718662119466574282752000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1261919426063 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-937103829489 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G019082P03LogValue.hi) - (1 : Rat)) = N3.frac (-937103829489) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (314327109478340661250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (691212623593310597332871413760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (555271124732390319399 : Int) * (-937103829489 : Int) * (691212623593310597332871413760000 : Int) = (-520346697391387148625474744957111 : Int) * 314327109478340661250 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS002G019082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G019082P03LogValue.hi) - (1 : Rat))) = N3.frac (-520346697391387148625474744957111) (691212623593310597332871413760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (251461687582672529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1080019724364547808332611584 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (43775666335000000 : Int) * (404776349047 : Int) * (1080019724364547808332611584 : Int) = (276864912440327613011640625 : Int) * 251461687582672529 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS002G019082Y * q11EdgeS002G019082P03AtanValue.hi) = N3.frac (276864912440327613011640625) (1080019724364547808332611584) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (691212623593310597332871413760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1080019724364547808332611584 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (691212623593310597332871413760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-520346697391387148625474744957111 : Int) * 1080019724364547808332611584 + (276864912440327613011640625 : Int) * 691212623593310597332871413760000) * (691212623593310597332871413760000 : Int) = (-343153153429577476298024744957111 : Int) * 691212623593310597332871413760000 * 1080019724364547808332611584 := rfl
  have hBridge77 : ((q11EdgeS002G019082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G019082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS002G019082Y * q11EdgeS002G019082P03AtanValue.hi)) = N3.frac (-343153153429577476298024744957111) (691212623593310597332871413760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (138242524718662119466574282752000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-545853575918 : Int) * 138242524718662119466574282752000 ≤ (-68630630686625596275618817374701 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 69018905966241880201662535041024 rfl
  have hInt80 : (-68630630686625596275618817374701 : Int) * 1099511627776 < ((-545853575918 : Int)+1) * 138242524718662119466574282752000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 69223618752420239264911747710975 rfl
  have hBridge81 : (rdn ((q11EdgeS002G019082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G019082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS002G019082Y * q11EdgeS002G019082P03AtanValue.lo))) = N3.frac (-545853575918) 1099511627776 := root129_rdn_cert (-545853575918 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (691212623593310597332871413760000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-545853575911 : Int)-1) * 691212623593310597332871413760000 < (-343153153429577476298024744957111 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 101640408285345162458558432804863 rfl
  have hInt84 : (-343153153429577476298024744957111 : Int) * 1099511627776 ≤ (-545853575911 : Int) * 691212623593310597332871413760000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 589572215307965434874312980955136 rfl
  have hBridge85 : (rup ((q11EdgeS002G019082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G019082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS002G019082Y * q11EdgeS002G019082P03AtanValue.hi))) = N3.frac (-545853575911) 1099511627776 := root129_rup_cert (-545853575911 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G019082P03.g.lo = N3.frac (-272926787959) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-545853575918 : Int) * 549755813888 = (-272926787959 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G019082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G019082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS002G019082Y * q11EdgeS002G019082P03AtanValue.lo))) = q11EdgeS002G019082P03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G019082P03.g.hi = N3.frac (-545853575911) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-545853575911 : Int) * 1099511627776 = (-545853575911 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G019082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G019082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS002G019082Y * q11EdgeS002G019082P03AtanValue.hi))) = q11EdgeS002G019082P03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G019082P03.l.lo = N3.frac (1261919426057) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1261919426057 : Int) * 2199023255552 = (1261919426057 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G019082P03LogValue.lo) = q11EdgeS002G019082P03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G019082P03.l.hi = N3.frac (1261919426063) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1261919426063 : Int) * 2199023255552 = (1261919426063 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G019082P03LogValue.hi) = q11EdgeS002G019082P03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G019082P03.a.lo = N3.frac (809552698093) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (809552698093 : Int) * 549755813888 = (809552698093 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS002G019082P03AtanValue.lo = q11EdgeS002G019082P03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G019082P03.a.hi = N3.frac (404776349047) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (404776349047 : Int) * 274877906944 = (404776349047 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS002G019082P03AtanValue.hi = q11EdgeS002G019082P03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G019082P03_exact : edge (q11EdgeS002G019082X - pinnedEdge 3) q11EdgeS002G019082Y = q11EdgeS002G019082P03 := by
  rw [q11EdgeS002G019082P03U_exact]
  exact q11EdgeS002G019082P03AtU_exact

end Li2Lean.P0.Q11Data
end
