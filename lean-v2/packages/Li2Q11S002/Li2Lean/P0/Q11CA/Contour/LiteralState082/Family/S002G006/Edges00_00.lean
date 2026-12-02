/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S002G006.Coordinates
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
def q11EdgeS002G006082P00U : Rat := ((2693291614584652207719 : Rat) / 1255518204436151405000)
def q11EdgeS002G006082P00LogArgument : Rat := ((7289992241046529751354780740922700723182961 : Rat) / 1576325961670577673545581288083474025000000)
def q11EdgeS002G006082P00AtanArgument : Rat := ((897763871528217402573 : Rat) / 63396915325000000000)
theorem q11EdgeS002G006082P00U_exact : q11EdgeS002G006082X - pinnedEdge 0 = q11EdgeS002G006082P00U := by
  have hBridge1 : q11EdgeS002G006082X = N3.frac (3007171165693690058969) (1255518204436151405000) := rfl
  have hBridge2 : pinnedEdge 0 = N3.frac (8) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1255518204436151405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1255518204436151405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3007171165693690058969 : Int) * 32 - (8 : Int) * 1255518204436151405000) * (1255518204436151405000 : Int) = (2693291614584652207719 : Int) * 1255518204436151405000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G006082X - pinnedEdge 0) = N3.frac (2693291614584652207719) (1255518204436151405000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G006082P00U = N3.frac (2693291614584652207719) (1255518204436151405000) := rfl
  have hInt9 : (1255518204436151405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1255518204436151405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2693291614584652207719 : Int) * 1255518204436151405000 = (2693291614584652207719 : Int) * 1255518204436151405000 := rfl
  have hBridge12 : (q11EdgeS002G006082X - pinnedEdge 0) = q11EdgeS002G006082P00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G006082P00LogArgument_exact : q11EdgeS002G006082P00U ^ 2 + q11EdgeS002G006082Y ^ 2 = q11EdgeS002G006082P00LogArgument := by
  have hBridge1 : q11EdgeS002G006082P00U = N3.frac (2693291614584652207719) (1255518204436151405000) := rfl
  have hInt2 : (1255518204436151405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1255518204436151405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1576325961670577673545581288083474025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2693291614584652207719 : Int) * (2693291614584652207719 : Int) * (1576325961670577673545581288083474025000000 : Int) = (7253819721192002772654155740922700723182961 : Int) * 1255518204436151405000 * 1255518204436151405000 := rfl
  have hBridge6 : (q11EdgeS002G006082P00U * q11EdgeS002G006082P00U) = N3.frac (7253819721192002772654155740922700723182961) (1576325961670577673545581288083474025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G006082P00U ^ 2) = (q11EdgeS002G006082P00U * q11EdgeS002G006082P00U) := pow_two q11EdgeS002G006082P00U
  have hBridge8 : (q11EdgeS002G006082P00U ^ 2) = N3.frac (7253819721192002772654155740922700723182961) (1576325961670577673545581288083474025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G006082Y = N3.frac (38038149195000000) (251103640887230281) := rfl
  have hInt10 : (251103640887230281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (251103640887230281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (63053038466823106941823251523338961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (38038149195000000 : Int) * (38038149195000000 : Int) * (63053038466823106941823251523338961 : Int) = (1446900794181079148025000000000000 : Int) * 251103640887230281 * 251103640887230281 := rfl
  have hBridge14 : (q11EdgeS002G006082Y * q11EdgeS002G006082Y) = N3.frac (1446900794181079148025000000000000) (63053038466823106941823251523338961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G006082Y ^ 2) = (q11EdgeS002G006082Y * q11EdgeS002G006082Y) := pow_two q11EdgeS002G006082Y
  have hBridge16 : (q11EdgeS002G006082Y ^ 2) = N3.frac (1446900794181079148025000000000000) (63053038466823106941823251523338961) := hBridge15.trans hBridge14
  have hInt17 : (1576325961670577673545581288083474025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (63053038466823106941823251523338961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1576325961670577673545581288083474025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((7253819721192002772654155740922700723182961 : Int) * 63053038466823106941823251523338961 + (1446900794181079148025000000000000 : Int) * 1576325961670577673545581288083474025000000) * (1576325961670577673545581288083474025000000 : Int) = (7289992241046529751354780740922700723182961 : Int) * 1576325961670577673545581288083474025000000 * 63053038466823106941823251523338961 := rfl
  have hBridge21 : ((q11EdgeS002G006082P00U ^ 2) + (q11EdgeS002G006082Y ^ 2)) = N3.frac (7289992241046529751354780740922700723182961) (1576325961670577673545581288083474025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G006082P00LogArgument = N3.frac (7289992241046529751354780740922700723182961) (1576325961670577673545581288083474025000000) := rfl
  have hInt23 : (1576325961670577673545581288083474025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1576325961670577673545581288083474025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7289992241046529751354780740922700723182961 : Int) * 1576325961670577673545581288083474025000000 = (7289992241046529751354780740922700723182961 : Int) * 1576325961670577673545581288083474025000000 := rfl
  have hBridge26 : ((q11EdgeS002G006082P00U ^ 2) + (q11EdgeS002G006082Y ^ 2)) = q11EdgeS002G006082P00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G006082P00AtanArgument_exact : q11EdgeS002G006082P00U / q11EdgeS002G006082Y = q11EdgeS002G006082P00AtanArgument := by
  have hBridge1 : q11EdgeS002G006082P00U = N3.frac (2693291614584652207719) (1255518204436151405000) := rfl
  have hBridge2 : q11EdgeS002G006082Y = N3.frac (38038149195000000) (251103640887230281) := rfl
  have hInt3 : (1255518204436151405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (251103640887230281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (63396915325000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (38038149195000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (2693291614584652207719 : Int) * 251103640887230281 * (63396915325000000000 : Int) = (897763871528217402573 : Int) * 1255518204436151405000 * (38038149195000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G006082P00U / q11EdgeS002G006082Y) = N3.frac (897763871528217402573) (63396915325000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G006082P00AtanArgument = N3.frac (897763871528217402573) (63396915325000000000) := rfl
  have hInt10 : (63396915325000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (63396915325000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (897763871528217402573 : Int) * 63396915325000000000 = (897763871528217402573 : Int) * 63396915325000000000 := rfl
  have hBridge13 : (q11EdgeS002G006082P00U / q11EdgeS002G006082Y) = q11EdgeS002G006082P00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G006082P00LogK : Int := 2
def q11EdgeS002G006082P00LogDown : Rat := ((635610228335 : Rat) / 549755813888)
def q11EdgeS002G006082P00LogUp : Rat := ((1271220456671 : Rat) / 1099511627776)
def q11EdgeS002G006082P00LogY : Rat := ((85854414447 : Rat) / 1185366042223)
theorem q11EdgeS002G006082P00LogK_exact : logRed q11EdgeS002G006082P00LogArgument = q11EdgeS002G006082P00LogK := by
  have hBridge1 : q11EdgeS002G006082P00LogArgument = N3.frac (7289992241046529751354780740922700723182961) (1576325961670577673545581288083474025000000) := rfl
  have hInt2 : (1576325961670577673545581288083474025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-674177025232716017458822350646348394197359 : Int) * 7289992241046529751354780740922700723182961 + (3117848340091869355197190347622569697790932 : Int) * 1576325961670577673545581288083474025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G006082P00LogArgument.num = (7289992241046529751354780740922700723182961 : Int) ∧ q11EdgeS002G006082P00LogArgument.den = (1576325961670577673545581288083474025000000 : Nat) := N3.canonical hInt2 (-674177025232716017458822350646348394197359) (3117848340091869355197190347622569697790932) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 142 ≤ 7289992241046529751354780740922700723182961 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (7289992241046529751354780740922700723182961 : Nat) < 2 ^ (142 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 7289992241046529751354780740922700723182961 = 142 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1576325961670577673545581288083474025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1576325961670577673545581288083474025000000 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1576325961670577673545581288083474025000000 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (1576325961670577673545581288083474025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6305303846682310694182325152333896100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (7289992241046529751354780740922700723182961 : Int) * 1 * (6305303846682310694182325152333896100000000 : Int) = (7289992241046529751354780740922700723182961 : Int) * 1576325961670577673545581288083474025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS002G006082P00LogArgument / pow2z (2 : Int)) = N3.frac (7289992241046529751354780740922700723182961) (6305303846682310694182325152333896100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (6305303846682310694182325152333896100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6305303846682310694182325152333896099999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (7289992241046529751354780740922700723182961 : Int) * 3 ≤ (4 : Int) * 6305303846682310694182325152333896100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3351238663589653522664958386567482230451117 rfl
  have hBridge42 : (q11EdgeS002G006082P00LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (6305303846682310694182325152333896100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6305303846682310694182325152333896099999999 rfl
  have hInt45 : (2 : Int) * 6305303846682310694182325152333896100000000 ≤ (7289992241046529751354780740922700723182961 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9259369029774967865699691918100309969548883 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G006082P00LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (142 : Int) - 140 = 2 := rfl
  have he : (Nat.log2 q11EdgeS002G006082P00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G006082P00LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 7289992241046529751354780740922700723182961 : Int) - (Nat.log2 1576325961670577673545581288083474025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G006082P00LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS002G006082P00LogDown_exact : rdn (q11EdgeS002G006082P00LogArgument / pow2z q11EdgeS002G006082P00LogK) = q11EdgeS002G006082P00LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G006082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G006082P00LogK]
  have hBridge8 : pow2z q11EdgeS002G006082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G006082P00LogArgument = N3.frac (7289992241046529751354780740922700723182961) (1576325961670577673545581288083474025000000) := rfl
  have hInt10 : (1576325961670577673545581288083474025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6305303846682310694182325152333896100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7289992241046529751354780740922700723182961 : Int) * 1 * (6305303846682310694182325152333896100000000 : Int) = (7289992241046529751354780740922700723182961 : Int) * 1576325961670577673545581288083474025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G006082P00LogArgument / pow2z q11EdgeS002G006082P00LogK) = N3.frac (7289992241046529751354780740922700723182961) (6305303846682310694182325152333896100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6305303846682310694182325152333896100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1271220456670 : Int) * 6305303846682310694182325152333896100000000 ≤ (7289992241046529751354780740922700723182961 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4885423598827421339171291774657841977524736 rfl
  have hInt18 : (7289992241046529751354780740922700723182961 : Int) * 1099511627776 < ((1271220456670 : Int)+1) * 6305303846682310694182325152333896100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1419880247854889355011033377676054122475263 rfl
  have hBridge19 : (rdn (q11EdgeS002G006082P00LogArgument / pow2z q11EdgeS002G006082P00LogK)) = N3.frac (1271220456670) 1099511627776 := root129_rdn_cert (1271220456670 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G006082P00LogDown = N3.frac (635610228335) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1271220456670 : Int) * 549755813888 = (635610228335 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G006082P00LogArgument / pow2z q11EdgeS002G006082P00LogK)) = q11EdgeS002G006082P00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G006082P00LogUp_exact : rup (q11EdgeS002G006082P00LogArgument / pow2z q11EdgeS002G006082P00LogK) = q11EdgeS002G006082P00LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G006082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G006082P00LogK]
  have hBridge8 : pow2z q11EdgeS002G006082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G006082P00LogArgument = N3.frac (7289992241046529751354780740922700723182961) (1576325961670577673545581288083474025000000) := rfl
  have hInt10 : (1576325961670577673545581288083474025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6305303846682310694182325152333896100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7289992241046529751354780740922700723182961 : Int) * 1 * (6305303846682310694182325152333896100000000 : Int) = (7289992241046529751354780740922700723182961 : Int) * 1576325961670577673545581288083474025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G006082P00LogArgument / pow2z q11EdgeS002G006082P00LogK) = N3.frac (7289992241046529751354780740922700723182961) (6305303846682310694182325152333896100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6305303846682310694182325152333896100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1271220456671 : Int)-1) * 6305303846682310694182325152333896100000000 < (7289992241046529751354780740922700723182961 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4885423598827421339171291774657841977524735 rfl
  have hInt18 : (7289992241046529751354780740922700723182961 : Int) * 1099511627776 ≤ (1271220456671 : Int) * 6305303846682310694182325152333896100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1419880247854889355011033377676054122475264 rfl
  have hBridge19 : (rup (q11EdgeS002G006082P00LogArgument / pow2z q11EdgeS002G006082P00LogK)) = N3.frac (1271220456671) 1099511627776 := root129_rup_cert (1271220456671 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G006082P00LogUp = N3.frac (1271220456671) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1271220456671 : Int) * 1099511627776 = (1271220456671 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G006082P00LogArgument / pow2z q11EdgeS002G006082P00LogK)) = q11EdgeS002G006082P00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G006082P00LogY_exact : logCoordinate q11EdgeS002G006082P00LogDown = q11EdgeS002G006082P00LogY := by
  have hBridge1 : q11EdgeS002G006082P00LogDown = N3.frac (635610228335) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((635610228335 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (85854414447 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS002G006082P00LogDown - (1 : Rat)) = N3.frac (85854414447) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((635610228335 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1185366042223 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS002G006082P00LogDown + (1 : Rat)) = N3.frac (1185366042223) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1185366042223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1185366042223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (85854414447 : Int) * 549755813888 * (1185366042223 : Int) = (85854414447 : Int) * 549755813888 * (1185366042223 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G006082P00LogDown - (1 : Rat)) / (q11EdgeS002G006082P00LogDown + (1 : Rat))) = N3.frac (85854414447) (1185366042223) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G006082P00LogDown = ((q11EdgeS002G006082P00LogDown - (1 : Rat)) / (q11EdgeS002G006082P00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G006082P00LogDown = N3.frac (85854414447) (1185366042223) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G006082P00LogY = N3.frac (85854414447) (1185366042223) := rfl
  have hInt23 : (1185366042223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1185366042223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (85854414447 : Int) * 1185366042223 = (85854414447 : Int) * 1185366042223 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G006082P00LogDown = q11EdgeS002G006082P00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G006082P00LogH0 : Rat := ((2112256717845983675192626848047853532044066358922327567470955928922646122221324336746301564325863970275673216343669642528908 : Rat) / 2108557971669499098515655938873086532626525860743447376312520763419066975429685426317981084678615574860236541749938103864865)
def q11EdgeS002G006082P00LogH1 : Rat := ((1505395185824405497270412900991969232279248115593872586148468727229459647628247615594831406501832481 : Rat) / 4501962128085400247075784912874002098855595158513828038781338652744260196310178197022178849104215555)
def q11EdgeS002G006082P00LogH2 : Rat := ((214405810376356998654478150291829603712245316970744271917352801461616740448 : Rat) / 1068010738198582389380716819916219892206359030059745617798846686758753143265)
def q11EdgeS002G006082P00LogH3 : Rat := ((21806128474144601851360694576665615200612825032951 : Rat) / 152019973218998609984279186495580145637461505666957)
def q11EdgeS002G006082P00LogH4 : Rat := ((15522358018929944387441300 : Rat) / 139104172751486482859391171)
def q11EdgeS002G006082P00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G006082P00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G006082P00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G006082P00LogP1 : Rat := ((7370980480037242315809 : Rat) / 1405092654055419018781729)
def q11EdgeS002G006082P00LogP2 : Rat := ((54331353237090055165717655806726817291324481 : Rat) / 1974285366480501428367262162280261631655344229441)
def q11EdgeS002G006082P00LogP3 : Rat := ((400475344164599034044214048429396911714560505593283828277295020129 : Rat) / 2774053865450863349040822908873298421315218259895443163113887498074683489)
def q11EdgeS002G006082P00LogP4 : Rat := ((2951895944573456016207853170418590256481110838732508871344557407814141627483907229919361 : Rat) / 3897802708299047832966047543613854631043805332046604362581245586791567269532621815603618051172481)
def q11EdgeS002G006082P00LogP5 : Rat := ((21758367386552041662609760350615726099999092516070190671006772971898945561574456372733490812195195215965478049 : Rat) / 5476773952388309346793911529540484500328638599333629548863690294594979156960221886540210609554845648987627381168670399649)
def q11EdgeS002G006082P00LogP6 : Rat := ((160380501283754045588941506517079111186223276392685471863965919972239196125945382003068419778450963168089696421832875812342515176641 : Rat) / 7695374848422876657190355425789339469718499990073119410675076807858788744314168945900313226503899016134281032774523651445782449413818667529213121)
theorem q11EdgeS002G006082P00LogH6_exact : hsum (q11EdgeS002G006082P00LogY ^ 2) 6 0 = q11EdgeS002G006082P00LogH6 := by
  have hBridge1 : q11EdgeS002G006082P00LogY = N3.frac (85854414447) (1185366042223) := rfl
  have hInt2 : (1185366042223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1185366042223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1405092654055419018781729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (85854414447 : Int) * (85854414447 : Int) * (1405092654055419018781729 : Int) = (7370980480037242315809 : Int) * 1185366042223 * 1185366042223 := rfl
  have hBridge6 : (q11EdgeS002G006082P00LogY * q11EdgeS002G006082P00LogY) = N3.frac (7370980480037242315809) (1405092654055419018781729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G006082P00LogY ^ 2) = (q11EdgeS002G006082P00LogY * q11EdgeS002G006082P00LogY) := pow_two q11EdgeS002G006082P00LogY
  have hBridge8 : (q11EdgeS002G006082P00LogY ^ 2) = N3.frac (7370980480037242315809) (1405092654055419018781729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G006082P00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G006082P00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G006082P00LogH5_exact : hsum (q11EdgeS002G006082P00LogY ^ 2) 5 1 = q11EdgeS002G006082P00LogH5 := by
  have hBridge1 : q11EdgeS002G006082P00LogY = N3.frac (85854414447) (1185366042223) := rfl
  have hInt2 : (1185366042223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1185366042223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1405092654055419018781729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (85854414447 : Int) * (85854414447 : Int) * (1405092654055419018781729 : Int) = (7370980480037242315809 : Int) * 1185366042223 * 1185366042223 := rfl
  have hBridge6 : (q11EdgeS002G006082P00LogY * q11EdgeS002G006082P00LogY) = N3.frac (7370980480037242315809) (1405092654055419018781729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G006082P00LogY ^ 2) = (q11EdgeS002G006082P00LogY * q11EdgeS002G006082P00LogY) := pow_two q11EdgeS002G006082P00LogY
  have hBridge8 : (q11EdgeS002G006082P00LogY ^ 2) = N3.frac (7370980480037242315809) (1405092654055419018781729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G006082P00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G006082P00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1405092654055419018781729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7370980480037242315809 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1405092654055419018781729 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G006082P00LogY ^ 2) * q11EdgeS002G006082P00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G006082P00LogY ^ 2) * q11EdgeS002G006082P00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G006082P00LogY ^ 2) * q11EdgeS002G006082P00LogH6)) = q11EdgeS002G006082P00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G006082P00LogY ^ 2) 5 0 q11EdgeS002G006082P00LogH6 q11EdgeS002G006082P00LogH5 q11EdgeS002G006082P00LogH6_exact hBridge32
theorem q11EdgeS002G006082P00LogH4_exact : hsum (q11EdgeS002G006082P00LogY ^ 2) 4 2 = q11EdgeS002G006082P00LogH4 := by
  have hBridge1 : q11EdgeS002G006082P00LogY = N3.frac (85854414447) (1185366042223) := rfl
  have hInt2 : (1185366042223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1185366042223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1405092654055419018781729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (85854414447 : Int) * (85854414447 : Int) * (1405092654055419018781729 : Int) = (7370980480037242315809 : Int) * 1185366042223 * 1185366042223 := rfl
  have hBridge6 : (q11EdgeS002G006082P00LogY * q11EdgeS002G006082P00LogY) = N3.frac (7370980480037242315809) (1405092654055419018781729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G006082P00LogY ^ 2) = (q11EdgeS002G006082P00LogY * q11EdgeS002G006082P00LogY) := pow_two q11EdgeS002G006082P00LogY
  have hBridge8 : (q11EdgeS002G006082P00LogY ^ 2) = N3.frac (7370980480037242315809) (1405092654055419018781729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G006082P00LogH4 = N3.frac (15522358018929944387441300) (139104172751486482859391171) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G006082P00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1405092654055419018781729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (15456019194609609206599019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7370980480037242315809 : Int) * (1 : Int) * (15456019194609609206599019 : Int) = (7370980480037242315809 : Int) * 1405092654055419018781729 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G006082P00LogY ^ 2) * q11EdgeS002G006082P00LogH5) = N3.frac (7370980480037242315809) (15456019194609609206599019) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (15456019194609609206599019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (139104172751486482859391171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 15456019194609609206599019 + (7370980480037242315809 : Int) * 9) * (139104172751486482859391171 : Int) = (15522358018929944387441300 : Int) * 9 * 15456019194609609206599019 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G006082P00LogY ^ 2) * q11EdgeS002G006082P00LogH5)) = N3.frac (15522358018929944387441300) (139104172751486482859391171) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (139104172751486482859391171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (139104172751486482859391171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (15522358018929944387441300 : Int) * 139104172751486482859391171 = (15522358018929944387441300 : Int) * 139104172751486482859391171 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G006082P00LogY ^ 2) * q11EdgeS002G006082P00LogH5)) = q11EdgeS002G006082P00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G006082P00LogY ^ 2) 4 1 q11EdgeS002G006082P00LogH5 q11EdgeS002G006082P00LogH4 q11EdgeS002G006082P00LogH5_exact hBridge32
theorem q11EdgeS002G006082P00LogH3_exact : hsum (q11EdgeS002G006082P00LogY ^ 2) 3 3 = q11EdgeS002G006082P00LogH3 := by
  have hBridge1 : q11EdgeS002G006082P00LogY = N3.frac (85854414447) (1185366042223) := rfl
  have hInt2 : (1185366042223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1185366042223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1405092654055419018781729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (85854414447 : Int) * (85854414447 : Int) * (1405092654055419018781729 : Int) = (7370980480037242315809 : Int) * 1185366042223 * 1185366042223 := rfl
  have hBridge6 : (q11EdgeS002G006082P00LogY * q11EdgeS002G006082P00LogY) = N3.frac (7370980480037242315809) (1405092654055419018781729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G006082P00LogY ^ 2) = (q11EdgeS002G006082P00LogY * q11EdgeS002G006082P00LogY) := pow_two q11EdgeS002G006082P00LogY
  have hBridge8 : (q11EdgeS002G006082P00LogY ^ 2) = N3.frac (7370980480037242315809) (1405092654055419018781729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G006082P00LogH3 = N3.frac (21806128474144601851360694576665615200612825032951) (152019973218998609984279186495580145637461505666957) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G006082P00LogH4 = N3.frac (15522358018929944387441300) (139104172751486482859391171) := rfl
  have hInt19 : (1405092654055419018781729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (139104172751486482859391171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (21717139031285515712039883785082877948208786523851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7370980480037242315809 : Int) * (15522358018929944387441300 : Int) * (21717139031285515712039883785082877948208786523851 : Int) = (12712777551298019902972970226105321772005501300 : Int) * 1405092654055419018781729 * 139104172751486482859391171 := rfl
  have hBridge23 : ((q11EdgeS002G006082P00LogY ^ 2) * q11EdgeS002G006082P00LogH4) = N3.frac (12712777551298019902972970226105321772005501300) (21717139031285515712039883785082877948208786523851) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (21717139031285515712039883785082877948208786523851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (152019973218998609984279186495580145637461505666957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 21717139031285515712039883785082877948208786523851 + (12712777551298019902972970226105321772005501300 : Int) * 7) * (152019973218998609984279186495580145637461505666957 : Int) = (21806128474144601851360694576665615200612825032951 : Int) * 7 * 21717139031285515712039883785082877948208786523851 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G006082P00LogY ^ 2) * q11EdgeS002G006082P00LogH4)) = N3.frac (21806128474144601851360694576665615200612825032951) (152019973218998609984279186495580145637461505666957) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (152019973218998609984279186495580145637461505666957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (152019973218998609984279186495580145637461505666957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (21806128474144601851360694576665615200612825032951 : Int) * 152019973218998609984279186495580145637461505666957 = (21806128474144601851360694576665615200612825032951 : Int) * 152019973218998609984279186495580145637461505666957 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G006082P00LogY ^ 2) * q11EdgeS002G006082P00LogH4)) = q11EdgeS002G006082P00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G006082P00LogY ^ 2) 3 2 q11EdgeS002G006082P00LogH4 q11EdgeS002G006082P00LogH3 q11EdgeS002G006082P00LogH4_exact hBridge32
theorem q11EdgeS002G006082P00LogH2_exact : hsum (q11EdgeS002G006082P00LogY ^ 2) 2 4 = q11EdgeS002G006082P00LogH2 := by
  have hBridge1 : q11EdgeS002G006082P00LogY = N3.frac (85854414447) (1185366042223) := rfl
  have hInt2 : (1185366042223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1185366042223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1405092654055419018781729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (85854414447 : Int) * (85854414447 : Int) * (1405092654055419018781729 : Int) = (7370980480037242315809 : Int) * 1185366042223 * 1185366042223 := rfl
  have hBridge6 : (q11EdgeS002G006082P00LogY * q11EdgeS002G006082P00LogY) = N3.frac (7370980480037242315809) (1405092654055419018781729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G006082P00LogY ^ 2) = (q11EdgeS002G006082P00LogY * q11EdgeS002G006082P00LogY) := pow_two q11EdgeS002G006082P00LogY
  have hBridge8 : (q11EdgeS002G006082P00LogY ^ 2) = N3.frac (7370980480037242315809) (1405092654055419018781729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G006082P00LogH2 = N3.frac (214405810376356998654478150291829603712245316970744271917352801461616740448) (1068010738198582389380716819916219892206359030059745617798846686758753143265) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G006082P00LogH3 = N3.frac (21806128474144601851360694576665615200612825032951) (152019973218998609984279186495580145637461505666957) := rfl
  have hInt19 : (1405092654055419018781729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (152019973218998609984279186495580145637461505666957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (213602147639716477876143363983243978441271806011949123559769337351750628653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7370980480037242315809 : Int) * (21806128474144601851360694576665615200612825032951 : Int) * (213602147639716477876143363983243978441271806011949123559769337351750628653 : Int) = (160732547328104155666957261717125054194702191759029671516692821973222359 : Int) * 1405092654055419018781729 * 152019973218998609984279186495580145637461505666957 := rfl
  have hBridge23 : ((q11EdgeS002G006082P00LogY ^ 2) * q11EdgeS002G006082P00LogH3) = N3.frac (160732547328104155666957261717125054194702191759029671516692821973222359) (213602147639716477876143363983243978441271806011949123559769337351750628653) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (213602147639716477876143363983243978441271806011949123559769337351750628653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1068010738198582389380716819916219892206359030059745617798846686758753143265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 213602147639716477876143363983243978441271806011949123559769337351750628653 + (160732547328104155666957261717125054194702191759029671516692821973222359 : Int) * 5) * (1068010738198582389380716819916219892206359030059745617798846686758753143265 : Int) = (214405810376356998654478150291829603712245316970744271917352801461616740448 : Int) * 5 * 213602147639716477876143363983243978441271806011949123559769337351750628653 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G006082P00LogY ^ 2) * q11EdgeS002G006082P00LogH3)) = N3.frac (214405810376356998654478150291829603712245316970744271917352801461616740448) (1068010738198582389380716819916219892206359030059745617798846686758753143265) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1068010738198582389380716819916219892206359030059745617798846686758753143265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1068010738198582389380716819916219892206359030059745617798846686758753143265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (214405810376356998654478150291829603712245316970744271917352801461616740448 : Int) * 1068010738198582389380716819916219892206359030059745617798846686758753143265 = (214405810376356998654478150291829603712245316970744271917352801461616740448 : Int) * 1068010738198582389380716819916219892206359030059745617798846686758753143265 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G006082P00LogY ^ 2) * q11EdgeS002G006082P00LogH3)) = q11EdgeS002G006082P00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G006082P00LogY ^ 2) 2 3 q11EdgeS002G006082P00LogH3 q11EdgeS002G006082P00LogH2 q11EdgeS002G006082P00LogH3_exact hBridge32
theorem q11EdgeS002G006082P00LogH1_exact : hsum (q11EdgeS002G006082P00LogY ^ 2) 1 5 = q11EdgeS002G006082P00LogH1 := by
  have hBridge1 : q11EdgeS002G006082P00LogY = N3.frac (85854414447) (1185366042223) := rfl
  have hInt2 : (1185366042223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1185366042223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1405092654055419018781729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (85854414447 : Int) * (85854414447 : Int) * (1405092654055419018781729 : Int) = (7370980480037242315809 : Int) * 1185366042223 * 1185366042223 := rfl
  have hBridge6 : (q11EdgeS002G006082P00LogY * q11EdgeS002G006082P00LogY) = N3.frac (7370980480037242315809) (1405092654055419018781729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G006082P00LogY ^ 2) = (q11EdgeS002G006082P00LogY * q11EdgeS002G006082P00LogY) := pow_two q11EdgeS002G006082P00LogY
  have hBridge8 : (q11EdgeS002G006082P00LogY ^ 2) = N3.frac (7370980480037242315809) (1405092654055419018781729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G006082P00LogH1 = N3.frac (1505395185824405497270412900991969232279248115593872586148468727229459647628247615594831406501832481) (4501962128085400247075784912874002098855595158513828038781338652744260196310178197022178849104215555) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G006082P00LogH2 = N3.frac (214405810376356998654478150291829603712245316970744271917352801461616740448) (1068010738198582389380716819916219892206359030059745617798846686758753143265) := rfl
  have hInt19 : (1405092654055419018781729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1068010738198582389380716819916219892206359030059745617798846686758753143265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1500654042695133415691928304291334032951865052837942679593779550914753398770059399007392949701405185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7370980480037242315809 : Int) * (214405810376356998654478150291829603712245316970744271917352801461616740448 : Int) * (1500654042695133415691928304291334032951865052837942679593779550914753398770059399007392949701405185 : Int) = (1580381043090693859494865566878399775794354251976635518229725438235416286062738862479485600142432 : Int) * 1405092654055419018781729 * 1068010738198582389380716819916219892206359030059745617798846686758753143265 := rfl
  have hBridge23 : ((q11EdgeS002G006082P00LogY ^ 2) * q11EdgeS002G006082P00LogH2) = N3.frac (1580381043090693859494865566878399775794354251976635518229725438235416286062738862479485600142432) (1500654042695133415691928304291334032951865052837942679593779550914753398770059399007392949701405185) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1500654042695133415691928304291334032951865052837942679593779550914753398770059399007392949701405185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4501962128085400247075784912874002098855595158513828038781338652744260196310178197022178849104215555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1500654042695133415691928304291334032951865052837942679593779550914753398770059399007392949701405185 + (1580381043090693859494865566878399775794354251976635518229725438235416286062738862479485600142432 : Int) * 3) * (4501962128085400247075784912874002098855595158513828038781338652744260196310178197022178849104215555 : Int) = (1505395185824405497270412900991969232279248115593872586148468727229459647628247615594831406501832481 : Int) * 3 * 1500654042695133415691928304291334032951865052837942679593779550914753398770059399007392949701405185 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G006082P00LogY ^ 2) * q11EdgeS002G006082P00LogH2)) = N3.frac (1505395185824405497270412900991969232279248115593872586148468727229459647628247615594831406501832481) (4501962128085400247075784912874002098855595158513828038781338652744260196310178197022178849104215555) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4501962128085400247075784912874002098855595158513828038781338652744260196310178197022178849104215555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4501962128085400247075784912874002098855595158513828038781338652744260196310178197022178849104215555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1505395185824405497270412900991969232279248115593872586148468727229459647628247615594831406501832481 : Int) * 4501962128085400247075784912874002098855595158513828038781338652744260196310178197022178849104215555 = (1505395185824405497270412900991969232279248115593872586148468727229459647628247615594831406501832481 : Int) * 4501962128085400247075784912874002098855595158513828038781338652744260196310178197022178849104215555 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G006082P00LogY ^ 2) * q11EdgeS002G006082P00LogH2)) = q11EdgeS002G006082P00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G006082P00LogY ^ 2) 1 4 q11EdgeS002G006082P00LogH2 q11EdgeS002G006082P00LogH1 q11EdgeS002G006082P00LogH2_exact hBridge32
theorem q11EdgeS002G006082P00LogH0_exact : hsum (q11EdgeS002G006082P00LogY ^ 2) 0 6 = q11EdgeS002G006082P00LogH0 := by
  have hBridge1 : q11EdgeS002G006082P00LogY = N3.frac (85854414447) (1185366042223) := rfl
  have hInt2 : (1185366042223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1185366042223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1405092654055419018781729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (85854414447 : Int) * (85854414447 : Int) * (1405092654055419018781729 : Int) = (7370980480037242315809 : Int) * 1185366042223 * 1185366042223 := rfl
  have hBridge6 : (q11EdgeS002G006082P00LogY * q11EdgeS002G006082P00LogY) = N3.frac (7370980480037242315809) (1405092654055419018781729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G006082P00LogY ^ 2) = (q11EdgeS002G006082P00LogY * q11EdgeS002G006082P00LogY) := pow_two q11EdgeS002G006082P00LogY
  have hBridge8 : (q11EdgeS002G006082P00LogY ^ 2) = N3.frac (7370980480037242315809) (1405092654055419018781729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G006082P00LogH0 = N3.frac (2112256717845983675192626848047853532044066358922327567470955928922646122221324336746301564325863970275673216343669642528908) (2108557971669499098515655938873086532626525860743447376312520763419066975429685426317981084678615574860236541749938103864865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G006082P00LogH1 = N3.frac (1505395185824405497270412900991969232279248115593872586148468727229459647628247615594831406501832481) (4501962128085400247075784912874002098855595158513828038781338652744260196310178197022178849104215555) := rfl
  have hInt19 : (1405092654055419018781729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4501962128085400247075784912874002098855595158513828038781338652744260196310178197022178849104215555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2108557971669499098515655938873086532626525860743447376312520763419066975429685426317981084678615574860236541749938103864865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7370980480037242315809 : Int) * (1505395185824405497270412900991969232279248115593872586148468727229459647628247615594831406501832481 : Int) * (2108557971669499098515655938873086532626525860743447376312520763419066975429685426317981084678615574860236541749938103864865 : Int) = (3698746176484576676970909174766999417540498178880191158435165503579146791638910428320479647248395415436674593731538664043 : Int) * 1405092654055419018781729 * 4501962128085400247075784912874002098855595158513828038781338652744260196310178197022178849104215555 := rfl
  have hBridge23 : ((q11EdgeS002G006082P00LogY ^ 2) * q11EdgeS002G006082P00LogH1) = N3.frac (3698746176484576676970909174766999417540498178880191158435165503579146791638910428320479647248395415436674593731538664043) (2108557971669499098515655938873086532626525860743447376312520763419066975429685426317981084678615574860236541749938103864865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2108557971669499098515655938873086532626525860743447376312520763419066975429685426317981084678615574860236541749938103864865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2108557971669499098515655938873086532626525860743447376312520763419066975429685426317981084678615574860236541749938103864865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2108557971669499098515655938873086532626525860743447376312520763419066975429685426317981084678615574860236541749938103864865 + (3698746176484576676970909174766999417540498178880191158435165503579146791638910428320479647248395415436674593731538664043 : Int) * 1) * (2108557971669499098515655938873086532626525860743447376312520763419066975429685426317981084678615574860236541749938103864865 : Int) = (2112256717845983675192626848047853532044066358922327567470955928922646122221324336746301564325863970275673216343669642528908 : Int) * 1 * 2108557971669499098515655938873086532626525860743447376312520763419066975429685426317981084678615574860236541749938103864865 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G006082P00LogY ^ 2) * q11EdgeS002G006082P00LogH1)) = N3.frac (2112256717845983675192626848047853532044066358922327567470955928922646122221324336746301564325863970275673216343669642528908) (2108557971669499098515655938873086532626525860743447376312520763419066975429685426317981084678615574860236541749938103864865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2108557971669499098515655938873086532626525860743447376312520763419066975429685426317981084678615574860236541749938103864865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2108557971669499098515655938873086532626525860743447376312520763419066975429685426317981084678615574860236541749938103864865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2112256717845983675192626848047853532044066358922327567470955928922646122221324336746301564325863970275673216343669642528908 : Int) * 2108557971669499098515655938873086532626525860743447376312520763419066975429685426317981084678615574860236541749938103864865 = (2112256717845983675192626848047853532044066358922327567470955928922646122221324336746301564325863970275673216343669642528908 : Int) * 2108557971669499098515655938873086532626525860743447376312520763419066975429685426317981084678615574860236541749938103864865 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G006082P00LogY ^ 2) * q11EdgeS002G006082P00LogH1)) = q11EdgeS002G006082P00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G006082P00LogY ^ 2) 0 5 q11EdgeS002G006082P00LogH1 q11EdgeS002G006082P00LogH0 q11EdgeS002G006082P00LogH1_exact hBridge32
theorem q11EdgeS002G006082P00LogP0_exact : (q11EdgeS002G006082P00LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G006082P00LogP0 := by
  have hBridge1 : q11EdgeS002G006082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G006082P00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G006082P00LogP1_exact : (q11EdgeS002G006082P00LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G006082P00LogP1 := by
  have hBridge1 : q11EdgeS002G006082P00LogP1 = N3.frac (7370980480037242315809) (1405092654055419018781729) := rfl
  have hBridge2 : q11EdgeS002G006082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G006082P00LogY = N3.frac (85854414447) (1185366042223) := rfl
  have hInt4 : (1185366042223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1185366042223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1405092654055419018781729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (85854414447 : Int) * (85854414447 : Int) * (1405092654055419018781729 : Int) = (7370980480037242315809 : Int) * 1185366042223 * 1185366042223 := rfl
  have hBridge8 : (q11EdgeS002G006082P00LogY * q11EdgeS002G006082P00LogY) = N3.frac (7370980480037242315809) (1405092654055419018781729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G006082P00LogY ^ 2) = (q11EdgeS002G006082P00LogY * q11EdgeS002G006082P00LogY) := pow_two q11EdgeS002G006082P00LogY
  have hBridge10 : (q11EdgeS002G006082P00LogY ^ 2) = N3.frac (7370980480037242315809) (1405092654055419018781729) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1405092654055419018781729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1405092654055419018781729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (7370980480037242315809 : Int) * (1405092654055419018781729 : Int) = (7370980480037242315809 : Int) * 1 * 1405092654055419018781729 := rfl
  have hBridge15 : (q11EdgeS002G006082P00LogP0 * (q11EdgeS002G006082P00LogY ^ 2)) = N3.frac (7370980480037242315809) (1405092654055419018781729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1405092654055419018781729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1405092654055419018781729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7370980480037242315809 : Int) * 1405092654055419018781729 = (7370980480037242315809 : Int) * 1405092654055419018781729 := rfl
  have hBridge19 : (q11EdgeS002G006082P00LogP0 * (q11EdgeS002G006082P00LogY ^ 2)) = q11EdgeS002G006082P00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G006082P00LogY ^ 2) 0 q11EdgeS002G006082P00LogP0 q11EdgeS002G006082P00LogP1 q11EdgeS002G006082P00LogP0_exact hBridge19
theorem q11EdgeS002G006082P00LogP2_exact : (q11EdgeS002G006082P00LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G006082P00LogP2 := by
  have hBridge1 : q11EdgeS002G006082P00LogP2 = N3.frac (54331353237090055165717655806726817291324481) (1974285366480501428367262162280261631655344229441) := rfl
  have hBridge2 : q11EdgeS002G006082P00LogP1 = N3.frac (7370980480037242315809) (1405092654055419018781729) := rfl
  have hBridge3 : q11EdgeS002G006082P00LogY = N3.frac (85854414447) (1185366042223) := rfl
  have hInt4 : (1185366042223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1185366042223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1405092654055419018781729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (85854414447 : Int) * (85854414447 : Int) * (1405092654055419018781729 : Int) = (7370980480037242315809 : Int) * 1185366042223 * 1185366042223 := rfl
  have hBridge8 : (q11EdgeS002G006082P00LogY * q11EdgeS002G006082P00LogY) = N3.frac (7370980480037242315809) (1405092654055419018781729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G006082P00LogY ^ 2) = (q11EdgeS002G006082P00LogY * q11EdgeS002G006082P00LogY) := pow_two q11EdgeS002G006082P00LogY
  have hBridge10 : (q11EdgeS002G006082P00LogY ^ 2) = N3.frac (7370980480037242315809) (1405092654055419018781729) := hBridge9.trans hBridge8
  have hInt11 : (1405092654055419018781729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1405092654055419018781729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1974285366480501428367262162280261631655344229441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7370980480037242315809 : Int) * (7370980480037242315809 : Int) * (1974285366480501428367262162280261631655344229441 : Int) = (54331353237090055165717655806726817291324481 : Int) * 1405092654055419018781729 * 1405092654055419018781729 := rfl
  have hBridge15 : (q11EdgeS002G006082P00LogP1 * (q11EdgeS002G006082P00LogY ^ 2)) = N3.frac (54331353237090055165717655806726817291324481) (1974285366480501428367262162280261631655344229441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1974285366480501428367262162280261631655344229441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1974285366480501428367262162280261631655344229441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (54331353237090055165717655806726817291324481 : Int) * 1974285366480501428367262162280261631655344229441 = (54331353237090055165717655806726817291324481 : Int) * 1974285366480501428367262162280261631655344229441 := rfl
  have hBridge19 : (q11EdgeS002G006082P00LogP1 * (q11EdgeS002G006082P00LogY ^ 2)) = q11EdgeS002G006082P00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G006082P00LogY ^ 2) 1 q11EdgeS002G006082P00LogP1 q11EdgeS002G006082P00LogP2 q11EdgeS002G006082P00LogP1_exact hBridge19
theorem q11EdgeS002G006082P00LogP3_exact : (q11EdgeS002G006082P00LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G006082P00LogP3 := by
  have hBridge1 : q11EdgeS002G006082P00LogP3 = N3.frac (400475344164599034044214048429396911714560505593283828277295020129) (2774053865450863349040822908873298421315218259895443163113887498074683489) := rfl
  have hBridge2 : q11EdgeS002G006082P00LogP2 = N3.frac (54331353237090055165717655806726817291324481) (1974285366480501428367262162280261631655344229441) := rfl
  have hBridge3 : q11EdgeS002G006082P00LogY = N3.frac (85854414447) (1185366042223) := rfl
  have hInt4 : (1185366042223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1185366042223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1405092654055419018781729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (85854414447 : Int) * (85854414447 : Int) * (1405092654055419018781729 : Int) = (7370980480037242315809 : Int) * 1185366042223 * 1185366042223 := rfl
  have hBridge8 : (q11EdgeS002G006082P00LogY * q11EdgeS002G006082P00LogY) = N3.frac (7370980480037242315809) (1405092654055419018781729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G006082P00LogY ^ 2) = (q11EdgeS002G006082P00LogY * q11EdgeS002G006082P00LogY) := pow_two q11EdgeS002G006082P00LogY
  have hBridge10 : (q11EdgeS002G006082P00LogY ^ 2) = N3.frac (7370980480037242315809) (1405092654055419018781729) := hBridge9.trans hBridge8
  have hInt11 : (1974285366480501428367262162280261631655344229441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1405092654055419018781729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2774053865450863349040822908873298421315218259895443163113887498074683489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (54331353237090055165717655806726817291324481 : Int) * (7370980480037242315809 : Int) * (2774053865450863349040822908873298421315218259895443163113887498074683489 : Int) = (400475344164599034044214048429396911714560505593283828277295020129 : Int) * 1974285366480501428367262162280261631655344229441 * 1405092654055419018781729 := rfl
  have hBridge15 : (q11EdgeS002G006082P00LogP2 * (q11EdgeS002G006082P00LogY ^ 2)) = N3.frac (400475344164599034044214048429396911714560505593283828277295020129) (2774053865450863349040822908873298421315218259895443163113887498074683489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2774053865450863349040822908873298421315218259895443163113887498074683489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2774053865450863349040822908873298421315218259895443163113887498074683489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (400475344164599034044214048429396911714560505593283828277295020129 : Int) * 2774053865450863349040822908873298421315218259895443163113887498074683489 = (400475344164599034044214048429396911714560505593283828277295020129 : Int) * 2774053865450863349040822908873298421315218259895443163113887498074683489 := rfl
  have hBridge19 : (q11EdgeS002G006082P00LogP2 * (q11EdgeS002G006082P00LogY ^ 2)) = q11EdgeS002G006082P00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G006082P00LogY ^ 2) 2 q11EdgeS002G006082P00LogP2 q11EdgeS002G006082P00LogP3 q11EdgeS002G006082P00LogP2_exact hBridge19
theorem q11EdgeS002G006082P00LogP4_exact : (q11EdgeS002G006082P00LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G006082P00LogP4 := by
  have hBridge1 : q11EdgeS002G006082P00LogP4 = N3.frac (2951895944573456016207853170418590256481110838732508871344557407814141627483907229919361) (3897802708299047832966047543613854631043805332046604362581245586791567269532621815603618051172481) := rfl
  have hBridge2 : q11EdgeS002G006082P00LogP3 = N3.frac (400475344164599034044214048429396911714560505593283828277295020129) (2774053865450863349040822908873298421315218259895443163113887498074683489) := rfl
  have hBridge3 : q11EdgeS002G006082P00LogY = N3.frac (85854414447) (1185366042223) := rfl
  have hInt4 : (1185366042223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1185366042223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1405092654055419018781729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (85854414447 : Int) * (85854414447 : Int) * (1405092654055419018781729 : Int) = (7370980480037242315809 : Int) * 1185366042223 * 1185366042223 := rfl
  have hBridge8 : (q11EdgeS002G006082P00LogY * q11EdgeS002G006082P00LogY) = N3.frac (7370980480037242315809) (1405092654055419018781729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G006082P00LogY ^ 2) = (q11EdgeS002G006082P00LogY * q11EdgeS002G006082P00LogY) := pow_two q11EdgeS002G006082P00LogY
  have hBridge10 : (q11EdgeS002G006082P00LogY ^ 2) = N3.frac (7370980480037242315809) (1405092654055419018781729) := hBridge9.trans hBridge8
  have hInt11 : (2774053865450863349040822908873298421315218259895443163113887498074683489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1405092654055419018781729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3897802708299047832966047543613854631043805332046604362581245586791567269532621815603618051172481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (400475344164599034044214048429396911714560505593283828277295020129 : Int) * (7370980480037242315809 : Int) * (3897802708299047832966047543613854631043805332046604362581245586791567269532621815603618051172481 : Int) = (2951895944573456016207853170418590256481110838732508871344557407814141627483907229919361 : Int) * 2774053865450863349040822908873298421315218259895443163113887498074683489 * 1405092654055419018781729 := rfl
  have hBridge15 : (q11EdgeS002G006082P00LogP3 * (q11EdgeS002G006082P00LogY ^ 2)) = N3.frac (2951895944573456016207853170418590256481110838732508871344557407814141627483907229919361) (3897802708299047832966047543613854631043805332046604362581245586791567269532621815603618051172481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3897802708299047832966047543613854631043805332046604362581245586791567269532621815603618051172481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3897802708299047832966047543613854631043805332046604362581245586791567269532621815603618051172481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2951895944573456016207853170418590256481110838732508871344557407814141627483907229919361 : Int) * 3897802708299047832966047543613854631043805332046604362581245586791567269532621815603618051172481 = (2951895944573456016207853170418590256481110838732508871344557407814141627483907229919361 : Int) * 3897802708299047832966047543613854631043805332046604362581245586791567269532621815603618051172481 := rfl
  have hBridge19 : (q11EdgeS002G006082P00LogP3 * (q11EdgeS002G006082P00LogY ^ 2)) = q11EdgeS002G006082P00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G006082P00LogY ^ 2) 3 q11EdgeS002G006082P00LogP3 q11EdgeS002G006082P00LogP4 q11EdgeS002G006082P00LogP3_exact hBridge19
theorem q11EdgeS002G006082P00LogP5_exact : (q11EdgeS002G006082P00LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G006082P00LogP5 := by
  have hBridge1 : q11EdgeS002G006082P00LogP5 = N3.frac (21758367386552041662609760350615726099999092516070190671006772971898945561574456372733490812195195215965478049) (5476773952388309346793911529540484500328638599333629548863690294594979156960221886540210609554845648987627381168670399649) := rfl
  have hBridge2 : q11EdgeS002G006082P00LogP4 = N3.frac (2951895944573456016207853170418590256481110838732508871344557407814141627483907229919361) (3897802708299047832966047543613854631043805332046604362581245586791567269532621815603618051172481) := rfl
  have hBridge3 : q11EdgeS002G006082P00LogY = N3.frac (85854414447) (1185366042223) := rfl
  have hInt4 : (1185366042223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1185366042223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1405092654055419018781729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (85854414447 : Int) * (85854414447 : Int) * (1405092654055419018781729 : Int) = (7370980480037242315809 : Int) * 1185366042223 * 1185366042223 := rfl
  have hBridge8 : (q11EdgeS002G006082P00LogY * q11EdgeS002G006082P00LogY) = N3.frac (7370980480037242315809) (1405092654055419018781729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G006082P00LogY ^ 2) = (q11EdgeS002G006082P00LogY * q11EdgeS002G006082P00LogY) := pow_two q11EdgeS002G006082P00LogY
  have hBridge10 : (q11EdgeS002G006082P00LogY ^ 2) = N3.frac (7370980480037242315809) (1405092654055419018781729) := hBridge9.trans hBridge8
  have hInt11 : (3897802708299047832966047543613854631043805332046604362581245586791567269532621815603618051172481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1405092654055419018781729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5476773952388309346793911529540484500328638599333629548863690294594979156960221886540210609554845648987627381168670399649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2951895944573456016207853170418590256481110838732508871344557407814141627483907229919361 : Int) * (7370980480037242315809 : Int) * (5476773952388309346793911529540484500328638599333629548863690294594979156960221886540210609554845648987627381168670399649 : Int) = (21758367386552041662609760350615726099999092516070190671006772971898945561574456372733490812195195215965478049 : Int) * 3897802708299047832966047543613854631043805332046604362581245586791567269532621815603618051172481 * 1405092654055419018781729 := rfl
  have hBridge15 : (q11EdgeS002G006082P00LogP4 * (q11EdgeS002G006082P00LogY ^ 2)) = N3.frac (21758367386552041662609760350615726099999092516070190671006772971898945561574456372733490812195195215965478049) (5476773952388309346793911529540484500328638599333629548863690294594979156960221886540210609554845648987627381168670399649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5476773952388309346793911529540484500328638599333629548863690294594979156960221886540210609554845648987627381168670399649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5476773952388309346793911529540484500328638599333629548863690294594979156960221886540210609554845648987627381168670399649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (21758367386552041662609760350615726099999092516070190671006772971898945561574456372733490812195195215965478049 : Int) * 5476773952388309346793911529540484500328638599333629548863690294594979156960221886540210609554845648987627381168670399649 = (21758367386552041662609760350615726099999092516070190671006772971898945561574456372733490812195195215965478049 : Int) * 5476773952388309346793911529540484500328638599333629548863690294594979156960221886540210609554845648987627381168670399649 := rfl
  have hBridge19 : (q11EdgeS002G006082P00LogP4 * (q11EdgeS002G006082P00LogY ^ 2)) = q11EdgeS002G006082P00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G006082P00LogY ^ 2) 4 q11EdgeS002G006082P00LogP4 q11EdgeS002G006082P00LogP5 q11EdgeS002G006082P00LogP4_exact hBridge19
theorem q11EdgeS002G006082P00LogP6_exact : (q11EdgeS002G006082P00LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G006082P00LogP6 := by
  have hBridge1 : q11EdgeS002G006082P00LogP6 = N3.frac (160380501283754045588941506517079111186223276392685471863965919972239196125945382003068419778450963168089696421832875812342515176641) (7695374848422876657190355425789339469718499990073119410675076807858788744314168945900313226503899016134281032774523651445782449413818667529213121) := rfl
  have hBridge2 : q11EdgeS002G006082P00LogP5 = N3.frac (21758367386552041662609760350615726099999092516070190671006772971898945561574456372733490812195195215965478049) (5476773952388309346793911529540484500328638599333629548863690294594979156960221886540210609554845648987627381168670399649) := rfl
  have hBridge3 : q11EdgeS002G006082P00LogY = N3.frac (85854414447) (1185366042223) := rfl
  have hInt4 : (1185366042223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1185366042223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1405092654055419018781729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (85854414447 : Int) * (85854414447 : Int) * (1405092654055419018781729 : Int) = (7370980480037242315809 : Int) * 1185366042223 * 1185366042223 := rfl
  have hBridge8 : (q11EdgeS002G006082P00LogY * q11EdgeS002G006082P00LogY) = N3.frac (7370980480037242315809) (1405092654055419018781729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G006082P00LogY ^ 2) = (q11EdgeS002G006082P00LogY * q11EdgeS002G006082P00LogY) := pow_two q11EdgeS002G006082P00LogY
  have hBridge10 : (q11EdgeS002G006082P00LogY ^ 2) = N3.frac (7370980480037242315809) (1405092654055419018781729) := hBridge9.trans hBridge8
  have hInt11 : (5476773952388309346793911529540484500328638599333629548863690294594979156960221886540210609554845648987627381168670399649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1405092654055419018781729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (7695374848422876657190355425789339469718499990073119410675076807858788744314168945900313226503899016134281032774523651445782449413818667529213121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (21758367386552041662609760350615726099999092516070190671006772971898945561574456372733490812195195215965478049 : Int) * (7370980480037242315809 : Int) * (7695374848422876657190355425789339469718499990073119410675076807858788744314168945900313226503899016134281032774523651445782449413818667529213121 : Int) = (160380501283754045588941506517079111186223276392685471863965919972239196125945382003068419778450963168089696421832875812342515176641 : Int) * 5476773952388309346793911529540484500328638599333629548863690294594979156960221886540210609554845648987627381168670399649 * 1405092654055419018781729 := rfl
  have hBridge15 : (q11EdgeS002G006082P00LogP5 * (q11EdgeS002G006082P00LogY ^ 2)) = N3.frac (160380501283754045588941506517079111186223276392685471863965919972239196125945382003068419778450963168089696421832875812342515176641) (7695374848422876657190355425789339469718499990073119410675076807858788744314168945900313226503899016134281032774523651445782449413818667529213121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (7695374848422876657190355425789339469718499990073119410675076807858788744314168945900313226503899016134281032774523651445782449413818667529213121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (7695374848422876657190355425789339469718499990073119410675076807858788744314168945900313226503899016134281032774523651445782449413818667529213121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (160380501283754045588941506517079111186223276392685471863965919972239196125945382003068419778450963168089696421832875812342515176641 : Int) * 7695374848422876657190355425789339469718499990073119410675076807858788744314168945900313226503899016134281032774523651445782449413818667529213121 = (160380501283754045588941506517079111186223276392685471863965919972239196125945382003068419778450963168089696421832875812342515176641 : Int) * 7695374848422876657190355425789339469718499990073119410675076807858788744314168945900313226503899016134281032774523651445782449413818667529213121 := rfl
  have hBridge19 : (q11EdgeS002G006082P00LogP5 * (q11EdgeS002G006082P00LogY ^ 2)) = q11EdgeS002G006082P00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G006082P00LogY ^ 2) 5 q11EdgeS002G006082P00LogP5 q11EdgeS002G006082P00LogP6 q11EdgeS002G006082P00LogP5_exact hBridge19
def q11EdgeS002G006082P00LogPositive : QI := ⟨((1683798355487 : Rat) / 1099511627776), ((1683798355489 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G006082P00LogPositive_exact : logPos q11EdgeS002G006082P00LogArgument q11EdgeS002G006082P00LogK = q11EdgeS002G006082P00LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G006082P00LogArgument q11EdgeS002G006082P00LogK q11EdgeS002G006082P00LogDown q11EdgeS002G006082P00LogUp q11EdgeS002G006082P00LogY q11EdgeS002G006082P00LogH0 q11EdgeS002G006082P00LogP6 q11EdgeS002G006082P00LogPositive
    q11EdgeS002G006082P00LogDown_exact q11EdgeS002G006082P00LogUp_exact q11EdgeS002G006082P00LogY_exact q11EdgeS002G006082P00LogH0_exact q11EdgeS002G006082P00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G006082P00LogDown = N3.frac (635610228335) (549755813888) := rfl
  have hBridge5 : q11EdgeS002G006082P00LogUp = N3.frac (1271220456671) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G006082P00LogY = N3.frac (85854414447) (1185366042223) := rfl
  have hBridge7 : q11EdgeS002G006082P00LogH0 = N3.frac (2112256717845983675192626848047853532044066358922327567470955928922646122221324336746301564325863970275673216343669642528908) (2108557971669499098515655938873086532626525860743447376312520763419066975429685426317981084678615574860236541749938103864865) := rfl
  have hBridge8 : q11EdgeS002G006082P00LogP6 = N3.frac (160380501283754045588941506517079111186223276392685471863965919972239196125945382003068419778450963168089696421832875812342515176641) (7695374848422876657190355425789339469718499990073119410675076807858788744314168945900313226503899016134281032774523651445782449413818667529213121) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (635610228335 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 635610228334 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G006082P00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (1185366042223 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1185366042222 rfl
  have hInt15 : (0 : Int) * 1185366042223 ≤ (85854414447 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 85854414447 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS002G006082P00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (1185366042223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2108557971669499098515655938873086532626525860743447376312520763419066975429685426317981084678615574860236541749938103864865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2499413017675630706212369454264775797871707120535818660840646057294569938240449398620447721845267167894964565871724632733516125076194895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (85854414447 : Int) * (2112256717845983675192626848047853532044066358922327567470955928922646122221324336746301564325863970275673216343669642528908 : Int) * (2499413017675630706212369454264775797871707120535818660840646057294569938240449398620447721845267167894964565871724632733516125076194895 : Int) = (181346563672409023564384017970919710028864068246087767259544805956996734381106995868224365998077155465392537157906907474529204610333876 : Int) * 1185366042223 * 2108557971669499098515655938873086532626525860743447376312520763419066975429685426317981084678615574860236541749938103864865 := rfl
  have hBridge21 : (q11EdgeS002G006082P00LogY * q11EdgeS002G006082P00LogH0) = N3.frac (181346563672409023564384017970919710028864068246087767259544805956996734381106995868224365998077155465392537157906907474529204610333876) (2499413017675630706212369454264775797871707120535818660840646057294569938240449398620447721845267167894964565871724632733516125076194895) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (2499413017675630706212369454264775797871707120535818660840646057294569938240449398620447721845267167894964565871724632733516125076194895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2499413017675630706212369454264775797871707120535818660840646057294569938240449398620447721845267167894964565871724632733516125076194895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (181346563672409023564384017970919710028864068246087767259544805956996734381106995868224365998077155465392537157906907474529204610333876 : Int) * (2499413017675630706212369454264775797871707120535818660840646057294569938240449398620447721845267167894964565871724632733516125076194895 : Int) = (362693127344818047128768035941839420057728136492175534519089611913993468762213991736448731996154310930785074315813814949058409220667752 : Int) * 1 * 2499413017675630706212369454264775797871707120535818660840646057294569938240449398620447721845267167894964565871724632733516125076194895 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS002G006082P00LogY * q11EdgeS002G006082P00LogH0)) = N3.frac (362693127344818047128768035941839420057728136492175534519089611913993468762213991736448731996154310930785074315813814949058409220667752) (2499413017675630706212369454264775797871707120535818660840646057294569938240449398620447721845267167894964565871724632733516125076194895) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (1185366042223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (7695374848422876657190355425789339469718499990073119410675076807858788744314168945900313226503899016134281032774523651445782449413818667529213121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (9121836027497443836586223946194583312965619889157238344211593972358109036914346337903226090796946123833156328933554049458393493927132940254098839473251607983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (85854414447 : Int) * (160380501283754045588941506517079111186223276392685471863965919972239196125945382003068419778450963168089696421832875812342515176641 : Int) * (9121836027497443836586223946194583312965619889157238344211593972358109036914346337903226090796946123833156328933554049458393493927132940254098839473251607983 : Int) = (13769374026433035378005916300557861495668406968095849620724687698380258678815031636177171137356500911499504921870452659362736095893723827332527 : Int) * 1185366042223 * 7695374848422876657190355425789339469718499990073119410675076807858788744314168945900313226503899016134281032774523651445782449413818667529213121 := rfl
  have hBridge31 : (q11EdgeS002G006082P00LogY * q11EdgeS002G006082P00LogP6) = N3.frac (13769374026433035378005916300557861495668406968095849620724687698380258678815031636177171137356500911499504921870452659362736095893723827332527) (9121836027497443836586223946194583312965619889157238344211593972358109036914346337903226090796946123833156328933554049458393493927132940254098839473251607983) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (1185366042223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1185366042223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1405092654055419018781729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (85854414447 : Int) * (85854414447 : Int) * (1405092654055419018781729 : Int) = (7370980480037242315809 : Int) * 1185366042223 * 1185366042223 := rfl
  have hBridge36 : (q11EdgeS002G006082P00LogY * q11EdgeS002G006082P00LogY) = N3.frac (7370980480037242315809) (1405092654055419018781729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS002G006082P00LogY ^ 2) = (q11EdgeS002G006082P00LogY * q11EdgeS002G006082P00LogY) := pow_two q11EdgeS002G006082P00LogY
  have hBridge38 : (q11EdgeS002G006082P00LogY ^ 2) = N3.frac (7370980480037242315809) (1405092654055419018781729) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1405092654055419018781729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1405092654055419018781729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 1405092654055419018781729 - (7370980480037242315809 : Int) * 1) * (1405092654055419018781729 : Int) = (1397721673575381776465920 : Int) * 1 * 1405092654055419018781729 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS002G006082P00LogY ^ 2)) = N3.frac (1397721673575381776465920) (1405092654055419018781729) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (9121836027497443836586223946194583312965619889157238344211593972358109036914346337903226090796946123833156328933554049458393493927132940254098839473251607983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1405092654055419018781729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (9073983755900461881167726825363887380708147960606808618090749578937925609832126823239745967345352771319076841833733582580687063402827440954904732474634403840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1397721673575381776465920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (13769374026433035378005916300557861495668406968095849620724687698380258678815031636177171137356500911499504921870452659362736095893723827332527 : Int) * 1405092654055419018781729 * (9073983755900461881167726825363887380708147960606808618090749578937925609832126823239745967345352771319076841833733582580687063402827440954904732474634403840 : Int) = (13769374026433035378005916300557861495668406968095849620724687698380258678815031636177171137356500911499504921870452659362736095893723827332527 : Int) * 9121836027497443836586223946194583312965619889157238344211593972358109036914346337903226090796946123833156328933554049458393493927132940254098839473251607983 * (1397721673575381776465920 : Int) := rfl
  have hBridge49 : ((q11EdgeS002G006082P00LogY * q11EdgeS002G006082P00LogP6) / ((1 : Rat) - (q11EdgeS002G006082P00LogY ^ 2))) = N3.frac (13769374026433035378005916300557861495668406968095849620724687698380258678815031636177171137356500911499504921870452659362736095893723827332527) (9073983755900461881167726825363887380708147960606808618090749578937925609832126823239745967345352771319076841833733582580687063402827440954904732474634403840) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (9073983755900461881167726825363887380708147960606808618090749578937925609832126823239745967345352771319076841833733582580687063402827440954904732474634403840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (4536991877950230940583863412681943690354073980303404309045374789468962804916063411619872983672676385659538420916866791290343531701413720477452366237317201920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (13769374026433035378005916300557861495668406968095849620724687698380258678815031636177171137356500911499504921870452659362736095893723827332527 : Int) * (4536991877950230940583863412681943690354073980303404309045374789468962804916063411619872983672676385659538420916866791290343531701413720477452366237317201920 : Int) = (13769374026433035378005916300557861495668406968095849620724687698380258678815031636177171137356500911499504921870452659362736095893723827332527 : Int) * 1 * 9073983755900461881167726825363887380708147960606808618090749578937925609832126823239745967345352771319076841833733582580687063402827440954904732474634403840 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS002G006082P00LogY * q11EdgeS002G006082P00LogP6) / ((1 : Rat) - (q11EdgeS002G006082P00LogY ^ 2)))) = N3.frac (13769374026433035378005916300557861495668406968095849620724687698380258678815031636177171137356500911499504921870452659362736095893723827332527) (4536991877950230940583863412681943690354073980303404309045374789468962804916063411619872983672676385659538420916866791290343531701413720477452366237317201920) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS002G006082P00LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS002G006082P00LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS002G006082P00LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS002G006082P00LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1271220456671 : Int) * 549755813888 - (635610228335 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge70 : (q11EdgeS002G006082P00LogUp - q11EdgeS002G006082P00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1271220456670 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (635610228335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 549755813888 * (1271220456670 : Int) = (1 : Int) * 1099511627776 * (635610228335 : Int) := rfl
  have hBridge76 : ((q11EdgeS002G006082P00LogUp - q11EdgeS002G006082P00LogDown) / q11EdgeS002G006082P00LogDown) = N3.frac (1) (1271220456670) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (2499413017675630706212369454264775797871707120535818660840646057294569938240449398620447721845267167894964565871724632733516125076194895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (4536991877950230940583863412681943690354073980303404309045374789468962804916063411619872983672676385659538420916866791290343531701413720477452366237317201920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (69869674920433556484991496555301932831452739296672426359298771757822027195707376538946043948559216339156891682119748585871290388201771295352766440054684909568 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((362693127344818047128768035941839420057728136492175534519089611913993468762213991736448731996154310930785074315813814949058409220667752 : Int) * 4536991877950230940583863412681943690354073980303404309045374789468962804916063411619872983672676385659538420916866791290343531701413720477452366237317201920 - (13769374026433035378005916300557861495668406968095849620724687698380258678815031636177171137356500911499504921870452659362736095893723827332527 : Int) * 2499413017675630706212369454264775797871707120535818660840646057294569938240449398620447721845267167894964565871724632733516125076194895) * (69869674920433556484991496555301932831452739296672426359298771757822027195707376538946043948559216339156891682119748585871290388201771295352766440054684909568 : Int) = (10138880898933550844381114128692214761507381989786234702753216230138344742184515604129313088261830299946096451509726137026336176360623937639662778168680499321 : Int) * 2499413017675630706212369454264775797871707120535818660840646057294569938240449398620447721845267167894964565871724632733516125076194895 * 4536991877950230940583863412681943690354073980303404309045374789468962804916063411619872983672676385659538420916866791290343531701413720477452366237317201920 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS002G006082P00LogY * q11EdgeS002G006082P00LogH0)) - ((2 : Rat) * ((q11EdgeS002G006082P00LogY * q11EdgeS002G006082P00LogP6) / ((1 : Rat) - (q11EdgeS002G006082P00LogY ^ 2))))) = N3.frac (10138880898933550844381114128692214761507381989786234702753216230138344742184515604129313088261830299946096451509726137026336176360623937639662778168680499321) (69869674920433556484991496555301932831452739296672426359298771757822027195707376538946043948559216339156891682119748585871290388201771295352766440054684909568) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS002G006082P00LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (69869674920433556484991496555301932831452739296672426359298771757822027195707376538946043948559216339156891682119748585871290388201771295352766440054684909568 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (33316457233635690920348881032610861221052522323929036311768899802123082731107414502594968771247490090921827164707063954291958994007955215145476551081984000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((10138880898933550844381114128692214761507381989786234702753216230138344742184515604129313088261830299946096451509726137026336176360623937639662778168680499321 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 69869674920433556484991496555301932831452739296672426359298771757822027195707376538946043948559216339156891682119748585871290388201771295352766440054684909568) * (33316457233635690920348881032610861221052522323929036311768899802123082731107414502594968771247490090921827164707063954291958994007955215145476551081984000000000000000000000 : Int) = (51021011950688568324394700877582232119271281216452358323259063027111865072976922953941176270981092594445840928228255223246895877919600395352599550638826216659038870171064781 : Int) * 69869674920433556484991496555301932831452739296672426359298771757822027195707376538946043948559216339156891682119748585871290388201771295352766440054684909568 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS002G006082P00LogY * q11EdgeS002G006082P00LogH0)) - ((2 : Rat) * ((q11EdgeS002G006082P00LogY * q11EdgeS002G006082P00LogP6) / ((1 : Rat) - (q11EdgeS002G006082P00LogY ^ 2))))) + ((q11EdgeS002G006082P00LogK : Rat) * L2.lo)) = N3.frac (51021011950688568324394700877582232119271281216452358323259063027111865072976922953941176270981092594445840928228255223246895877919600395352599550638826216659038870171064781) (33316457233635690920348881032610861221052522323929036311768899802123082731107414502594968771247490090921827164707063954291958994007955215145476551081984000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (2499413017675630706212369454264775797871707120535818660840646057294569938240449398620447721845267167894964565871724632733516125076194895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (4536991877950230940583863412681943690354073980303404309045374789468962804916063411619872983672676385659538420916866791290343531701413720477452366237317201920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (349348374602167782424957482776509664157263696483362131796493858789110135978536882694730219742796081695784458410598742929356451941008856476763832200273424547840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((362693127344818047128768035941839420057728136492175534519089611913993468762213991736448731996154310930785074315813814949058409220667752 : Int) * 4536991877950230940583863412681943690354073980303404309045374789468962804916063411619872983672676385659538420916866791290343531701413720477452366237317201920 + (13769374026433035378005916300557861495668406968095849620724687698380258678815031636177171137356500911499504921870452659362736095893723827332527 : Int) * 2499413017675630706212369454264775797871707120535818660840646057294569938240449398620447721845267167894964565871724632733516125076194895) * (349348374602167782424957482776509664157263696483362131796493858789110135978536882694730219742796081695784458410598742929356451941008856476763832200273424547840 : Int) = (50694404494669874705505641330909286718647195859601506448439167911533315312828128580483102956181122784085635158689001608889648931512661549557081524312811705763 : Int) * 2499413017675630706212369454264775797871707120535818660840646057294569938240449398620447721845267167894964565871724632733516125076194895 * 4536991877950230940583863412681943690354073980303404309045374789468962804916063411619872983672676385659538420916866791290343531701413720477452366237317201920 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS002G006082P00LogY * q11EdgeS002G006082P00LogH0)) + ((2 : Rat) * ((q11EdgeS002G006082P00LogY * q11EdgeS002G006082P00LogP6) / ((1 : Rat) - (q11EdgeS002G006082P00LogY ^ 2))))) = N3.frac (50694404494669874705505641330909286718647195859601506448439167911533315312828128580483102956181122784085635158689001608889648931512661549557081524312811705763) (349348374602167782424957482776509664157263696483362131796493858789110135978536882694730219742796081695784458410598742929356451941008856476763832200273424547840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (349348374602167782424957482776509664157263696483362131796493858789110135978536882694730219742796081695784458410598742929356451941008856476763832200273424547840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1271220456670 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (69869674920433556484991496555301932831452739296672426359298771757822027195707376538946043948559216339156891682119748585871290388201771295352766440054684909568 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((50694404494669874705505641330909286718647195859601506448439167911533315312828128580483102956181122784085635158689001608889648931512661549557081524312811705763 : Int) * 1271220456670 + (1 : Int) * 349348374602167782424957482776509664157263696483362131796493858789110135978536882694730219742796081695784458410598742929356451941008856476763832200273424547840) * (69869674920433556484991496555301932831452739296672426359298771757822027195707376538946043948559216339156891682119748585871290388201771295352766440054684909568 : Int) = (10138880898988937614612109405736957559213530460376653486738158938568536166865614299127033237387483132086007043301276361322239008849517591653705726083155769223 : Int) * 349348374602167782424957482776509664157263696483362131796493858789110135978536882694730219742796081695784458410598742929356451941008856476763832200273424547840 * 1271220456670 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS002G006082P00LogY * q11EdgeS002G006082P00LogH0)) + ((2 : Rat) * ((q11EdgeS002G006082P00LogY * q11EdgeS002G006082P00LogP6) / ((1 : Rat) - (q11EdgeS002G006082P00LogY ^ 2))))) + ((q11EdgeS002G006082P00LogUp - q11EdgeS002G006082P00LogDown) / q11EdgeS002G006082P00LogDown)) = N3.frac (10138880898988937614612109405736957559213530460376653486738158938568536166865614299127033237387483132086007043301276361322239008849517591653705726083155769223) (69869674920433556484991496555301932831452739296672426359298771757822027195707376538946043948559216339156891682119748585871290388201771295352766440054684909568) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS002G006082P00LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (69869674920433556484991496555301932831452739296672426359298771757822027195707376538946043948559216339156891682119748585871290388201771295352766440054684909568 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (33316457233635690920348881032610861221052522323929036311768899802123082731107414502594968771247490090921827164707063954291958994007955215145476551081984000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((10138880898988937614612109405736957559213530460376653486738158938568536166865614299127033237387483132086007043301276361322239008849517591653705726083155769223 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 69869674920433556484991496555301932831452739296672426359298771757822027195707376538946043948559216339156891682119748585871290388201771295352766440054684909568) * (33316457233635690920348881032610861221052522323929036311768899802123082731107414502594968771247490090921827164707063954291958994007955215145476551081984000000000000000000000 : Int) = (51021011950714978794580331021170112211260861115144023328775042883137339753591249544723992301253131810114425122263150479753919029247273902654781523471925015645810230988072499 : Int) * 69869674920433556484991496555301932831452739296672426359298771757822027195707376538946043948559216339156891682119748585871290388201771295352766440054684909568 * 250000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS002G006082P00LogY * q11EdgeS002G006082P00LogH0)) + ((2 : Rat) * ((q11EdgeS002G006082P00LogY * q11EdgeS002G006082P00LogP6) / ((1 : Rat) - (q11EdgeS002G006082P00LogY ^ 2))))) + ((q11EdgeS002G006082P00LogUp - q11EdgeS002G006082P00LogDown) / q11EdgeS002G006082P00LogDown)) + ((q11EdgeS002G006082P00LogK : Rat) * L2.hi)) = N3.frac (51021011950714978794580331021170112211260861115144023328775042883137339753591249544723992301253131810114425122263150479753919029247273902654781523471925015645810230988072499) (33316457233635690920348881032610861221052522323929036311768899802123082731107414502594968771247490090921827164707063954291958994007955215145476551081984000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (33316457233635690920348881032610861221052522323929036311768899802123082731107414502594968771247490090921827164707063954291958994007955215145476551081984000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1683798355487 : Int) * 33316457233635690920348881032610861221052522323929036311768899802123082731107414502594968771247490090921827164707063954291958994007955215145476551081984000000000000000000000 ≤ (51021011950688568324394700877582232119271281216452358323259063027111865072976922953941176270981092594445840928228255223246895877919600395352599550638826216659038870171064781 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 31595088637746984808281202732418716945519041715413079478218372630624429349738485191921886467624887862413515859632873092330528892091185217216744431517268525443368932454957056 rfl
  have hInt114 : (51021011950688568324394700877582232119271281216452358323259063027111865072976922953941176270981092594445840928228255223246895877919600395352599550638826216659038870171064781 : Int) * 1099511627776 < ((1683798355487 : Int)+1) * 33316457233635690920348881032610861221052522323929036311768899802123082731107414502594968771247490090921827164707063954291958994007955215145476551081984000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1721368595888706112067678300192144275533480608515956833550527171498653381368929310673082303622602228508311305074190861961430101916769997928732119564715474556631067545042943 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS002G006082P00LogY * q11EdgeS002G006082P00LogH0)) - ((2 : Rat) * ((q11EdgeS002G006082P00LogY * q11EdgeS002G006082P00LogP6) / ((1 : Rat) - (q11EdgeS002G006082P00LogY ^ 2))))) + ((q11EdgeS002G006082P00LogK : Rat) * L2.lo))) = N3.frac (1683798355487) 1099511627776 := root129_rdn_cert (1683798355487 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (33316457233635690920348881032610861221052522323929036311768899802123082731107414502594968771247490090921827164707063954291958994007955215145476551081984000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1683798355489 : Int)-1) * 33316457233635690920348881032610861221052522323929036311768899802123082731107414502594968771247490090921827164707063954291958994007955215145476551081984000000000000000000000 < (51021011950714978794580331021170112211260861115144023328775042883137339753591249544723992301253131810114425122263150479753919029247273902654781523471925015645810230988072499 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27317250468243009948534970548375468565348282330055073444645260633833288116325762222883247815048729100104401522623890230446043466976353268354738724610882948090150216190132223 rfl
  have hInt118 : (51021011950714978794580331021170112211260861115144023328775042883137339753591249544723992301253131810114425122263150479753919029247273902654781523471925015645810230988072499 : Int) * 1099511627776 ≤ (1683798355489 : Int) * 33316457233635690920348881032610861221052522323929036311768899802123082731107414502594968771247490090921827164707063954291958994007955215145476551081984000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5999206765392680971813910484235392655704239993873962867123639168289794614781652279711720956198760990817425642083173723845915527031601946790737826471101051909849783809867776 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS002G006082P00LogY * q11EdgeS002G006082P00LogH0)) + ((2 : Rat) * ((q11EdgeS002G006082P00LogY * q11EdgeS002G006082P00LogP6) / ((1 : Rat) - (q11EdgeS002G006082P00LogY ^ 2))))) + ((q11EdgeS002G006082P00LogUp - q11EdgeS002G006082P00LogDown) / q11EdgeS002G006082P00LogDown)) + ((q11EdgeS002G006082P00LogK : Rat) * L2.hi))) = N3.frac (1683798355489) 1099511627776 := root129_rup_cert (1683798355489 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS002G006082P00LogPositive.lo = N3.frac (1683798355487) (1099511627776) := rfl
  have hBridge121 : q11EdgeS002G006082P00LogPositive.hi = N3.frac (1683798355489) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1683798355487 : Int) * 1099511627776 = (1683798355487 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS002G006082P00LogY * q11EdgeS002G006082P00LogH0)) - ((2 : Rat) * ((q11EdgeS002G006082P00LogY * q11EdgeS002G006082P00LogP6) / ((1 : Rat) - (q11EdgeS002G006082P00LogY ^ 2))))) + ((q11EdgeS002G006082P00LogK : Rat) * L2.lo))) = q11EdgeS002G006082P00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1683798355489 : Int) * 1099511627776 = (1683798355489 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS002G006082P00LogY * q11EdgeS002G006082P00LogH0)) + ((2 : Rat) * ((q11EdgeS002G006082P00LogY * q11EdgeS002G006082P00LogP6) / ((1 : Rat) - (q11EdgeS002G006082P00LogY ^ 2))))) + ((q11EdgeS002G006082P00LogUp - q11EdgeS002G006082P00LogDown) / q11EdgeS002G006082P00LogDown)) + ((q11EdgeS002G006082P00LogK : Rat) * L2.hi))) = q11EdgeS002G006082P00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS002G006082P00LogValue : QI := ⟨((1683798355487 : Rat) / 1099511627776), ((1683798355489 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G006082P00LogValue_exact : logI q11EdgeS002G006082P00LogArgument = q11EdgeS002G006082P00LogValue := by
  refine q11LogI082_exact q11EdgeS002G006082P00LogArgument q11EdgeS002G006082P00LogK q11EdgeS002G006082P00LogPositive q11EdgeS002G006082P00LogValue q11EdgeS002G006082P00LogK_exact q11EdgeS002G006082P00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G006082P00LogArgument = N3.frac (7289992241046529751354780740922700723182961) (1576325961670577673545581288083474025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1576325961670577673545581288083474025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1576325961670577673545581288083474024999999 rfl
  have hInt7 : (0 : Int) * 1576325961670577673545581288083474025000000 < (7289992241046529751354780740922700723182961 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7289992241046529751354780740922700723182960 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G006082P00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G006082P00LogPositive.lo = N3.frac (1683798355487) (1099511627776) := rfl
  have hBridge10 : q11EdgeS002G006082P00LogPositive.hi = N3.frac (1683798355489) (1099511627776) := rfl
  have hBridge11 : q11EdgeS002G006082P00LogValue.lo = N3.frac (1683798355487) (1099511627776) := rfl
  have hBridge12 : q11EdgeS002G006082P00LogValue.hi = N3.frac (1683798355489) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1683798355487 : Int) * 1099511627776 = (1683798355487 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS002G006082P00LogPositive.lo = q11EdgeS002G006082P00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1683798355489 : Int) * 1099511627776 = (1683798355489 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS002G006082P00LogPositive.hi = q11EdgeS002G006082P00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G006082P00AtanMagnitude : Rat := ((897763871528217402573 : Rat) / 63396915325000000000)
def q11EdgeS002G006082P00AtanReduced : Rat := ((63396915325000000000 : Rat) / 897763871528217402573)
def q11EdgeS002G006082P00AtanRatio : Rat := ((63396915325000000000 : Rat) / 897763871528217402573)
def q11EdgeS002G006082P00AtanDown : Rat := ((38821814831 : Rat) / 549755813888)
def q11EdgeS002G006082P00AtanUp : Rat := ((77643629663 : Rat) / 1099511627776)
def q11EdgeS002G006082P00AtanIndex : Nat := 0
theorem q11EdgeS002G006082P00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G006082P00AtanArgument = q11EdgeS002G006082P00AtanMagnitude := by
  have hBridge1 : q11EdgeS002G006082P00AtanArgument = N3.frac (897763871528217402573) (63396915325000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (63396915325000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 63396915324999999999 rfl
  have hInt5 : (0 : Int) * 63396915325000000000 ≤ (897763871528217402573 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 897763871528217402573 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G006082P00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G006082P00AtanMagnitude = N3.frac (897763871528217402573) (63396915325000000000) := rfl
  have hInt8 : (63396915325000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (63396915325000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (897763871528217402573 : Int) * 63396915325000000000 = (897763871528217402573 : Int) * 63396915325000000000 := rfl
  have hBridge11 : q11EdgeS002G006082P00AtanArgument = q11EdgeS002G006082P00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G006082P00AtanReduced_exact : q11AtanPArg082 q11EdgeS002G006082P00AtanMagnitude = q11EdgeS002G006082P00AtanReduced := by
  have hBridge1 : q11EdgeS002G006082P00AtanMagnitude = N3.frac (897763871528217402573) (63396915325000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (63396915325000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 63396915324999999999 rfl
  have hInt5 : (1 : Int) * 63396915325000000000 < (897763871528217402573 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 834366956203217402572 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G006082P00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (63396915325000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (897763871528217402573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (897763871528217402573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 63396915325000000000 * (897763871528217402573 : Int) = (63396915325000000000 : Int) * 1 * (897763871528217402573 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G006082P00AtanMagnitude) = N3.frac (63396915325000000000) (897763871528217402573) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G006082P00AtanReduced = N3.frac (63396915325000000000) (897763871528217402573) := rfl
  have hInt14 : (897763871528217402573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (897763871528217402573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (63396915325000000000 : Int) * 897763871528217402573 = (63396915325000000000 : Int) * 897763871528217402573 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G006082P00AtanMagnitude) = q11EdgeS002G006082P00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G006082P00AtanIndex_exact : atIdx q11EdgeS002G006082P00AtanReduced = q11EdgeS002G006082P00AtanIndex := by
  have hBridge1 : q11EdgeS002G006082P00AtanReduced = N3.frac (63396915325000000000) (897763871528217402573) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (897763871528217402573 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 897763871528217402572 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (63396915325000000000 : Int) * 8 < (1 : Int) * 897763871528217402573 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 390588548928217402572 rfl
  have hBridge13 : q11EdgeS002G006082P00AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G006082P00AtanIndex]
theorem q11EdgeS002G006082P00AtanRatio_exact : (q11EdgeS002G006082P00AtanReduced - (q11EdgeS002G006082P00AtanIndex : Rat) / 4) / (1 + q11EdgeS002G006082P00AtanReduced * ((q11EdgeS002G006082P00AtanIndex : Rat) / 4)) = q11EdgeS002G006082P00AtanRatio := by
  have hBridge1 : q11EdgeS002G006082P00AtanReduced = N3.frac (63396915325000000000) (897763871528217402573) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G006082P00AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G006082P00AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G006082P00AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G006082P00AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (897763871528217402573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (897763871528217402573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((63396915325000000000 : Int) * 1 - (0 : Int) * 897763871528217402573) * (897763871528217402573 : Int) = (63396915325000000000 : Int) * 897763871528217402573 * 1 := rfl
  have hBridge16 : (q11EdgeS002G006082P00AtanReduced - ((q11EdgeS002G006082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (63396915325000000000) (897763871528217402573) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (897763871528217402573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (63396915325000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 897763871528217402573 * 1 := rfl
  have hBridge22 : (q11EdgeS002G006082P00AtanReduced * ((q11EdgeS002G006082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G006082P00AtanReduced * ((q11EdgeS002G006082P00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (897763871528217402573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (897763871528217402573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (63396915325000000000 : Int) * 1 * (897763871528217402573 : Int) = (63396915325000000000 : Int) * 897763871528217402573 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G006082P00AtanReduced - ((q11EdgeS002G006082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G006082P00AtanReduced * ((q11EdgeS002G006082P00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (63396915325000000000) (897763871528217402573) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G006082P00AtanRatio = N3.frac (63396915325000000000) (897763871528217402573) := rfl
  have hInt35 : (897763871528217402573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (897763871528217402573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (63396915325000000000 : Int) * 897763871528217402573 = (63396915325000000000 : Int) * 897763871528217402573 := rfl
  have hBridge38 : ((q11EdgeS002G006082P00AtanReduced - ((q11EdgeS002G006082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G006082P00AtanReduced * ((q11EdgeS002G006082P00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G006082P00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G006082P00AtanDown_exact : rdn q11EdgeS002G006082P00AtanRatio = q11EdgeS002G006082P00AtanDown := by
  have hBridge1 : q11EdgeS002G006082P00AtanRatio = N3.frac (63396915325000000000) (897763871528217402573) := rfl
  have hInt2 : 0 < (897763871528217402573 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (77643629662 : Int) * 897763871528217402573 ≤ (63396915325000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 107732078798422079674 rfl
  have hInt4 : (63396915325000000000 : Int) * 1099511627776 < ((77643629662 : Int)+1) * 897763871528217402573 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 790031792729795322898 rfl
  have hBridge5 : (rdn q11EdgeS002G006082P00AtanRatio) = N3.frac (77643629662) 1099511627776 := root129_rdn_cert (77643629662 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G006082P00AtanDown = N3.frac (38821814831) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (77643629662 : Int) * 549755813888 = (38821814831 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G006082P00AtanRatio) = q11EdgeS002G006082P00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G006082P00AtanUp_exact : rup q11EdgeS002G006082P00AtanRatio = q11EdgeS002G006082P00AtanUp := by
  have hBridge1 : q11EdgeS002G006082P00AtanRatio = N3.frac (63396915325000000000) (897763871528217402573) := rfl
  have hInt2 : 0 < (897763871528217402573 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((77643629663 : Int)-1) * 897763871528217402573 < (63396915325000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 107732078798422079673 rfl
  have hInt4 : (63396915325000000000 : Int) * 1099511627776 ≤ (77643629663 : Int) * 897763871528217402573 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 790031792729795322899 rfl
  have hBridge5 : (rup q11EdgeS002G006082P00AtanRatio) = N3.frac (77643629663) 1099511627776 := root129_rup_cert (77643629663 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G006082P00AtanUp = N3.frac (77643629663) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (77643629663 : Int) * 1099511627776 = (77643629663 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G006082P00AtanRatio) = q11EdgeS002G006082P00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G006082P00AtanH0 : Rat := ((8723307993879962693694849919440193705492618856964226702776357350604314135423834022324897965950418003823194392631684174437 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS002G006082P00AtanH1 : Rat := ((9608241133949909259851826132874952789081868311219689299752485676109889081930016877676273563667643 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS002G006082P00AtanH2 : Rat := ((19063758754634306908343266852505215367255974163175546204029781114412615717 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS002G006082P00AtanH3 : Rat := ((9008110744298588874162764222489975190055040049919 : Rat) / (693 * 2 ^ 156))
def q11EdgeS002G006082P00AtanH4 : Rat := ((3310981804179278166414935 : Rat) / (99 * 2 ^ 78))
def q11EdgeS002G006082P00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G006082P00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G006082P00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G006082P00AtanP1 : Rat := ((1507133306772451558561 : Rat) / (1 * 2 ^ 78))
def q11EdgeS002G006082P00AtanP2 : Rat := ((2271450804382864578954466475655318012390721 : Rat) / (1 * 2 ^ 156))
def q11EdgeS002G006082P00AtanP3 : Rat := ((3423379161980491696670123956695746621467951466952935146144512481 : Rat) / (1 * 2 ^ 234))
def q11EdgeS002G006082P00AtanP4 : Rat := ((5159488756731562527525073996854617945986017816868796105572073288520675162085966899841 : Rat) / (1 * 2 ^ 312))
def q11EdgeS002G006082P00AtanP5 : Rat := ((7776037351188124718169832425461701817178039706219471219384980065199332114620621308989243631994837833088801 : Rat) / (1 * 2 ^ 390))
def q11EdgeS002G006082P00AtanP6 : Rat := ((11719524886682253605789434856517229168649833001728443074335509400947175966137287418265965098886736521435957652381998309164775361 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS002G006082P00AtanH6_exact : hsum (-q11EdgeS002G006082P00AtanDown ^ 2) 6 0 = q11EdgeS002G006082P00AtanH6 := by
  have hBridge1 : q11EdgeS002G006082P00AtanDown = N3.frac (38821814831) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (38821814831 : Int) * (38821814831 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1507133306772451558561 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G006082P00AtanDown * q11EdgeS002G006082P00AtanDown) = N3.frac (1507133306772451558561) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G006082P00AtanDown ^ 2) = (q11EdgeS002G006082P00AtanDown * q11EdgeS002G006082P00AtanDown) := pow_two q11EdgeS002G006082P00AtanDown
  have hBridge8 : (q11EdgeS002G006082P00AtanDown ^ 2) = N3.frac (1507133306772451558561) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G006082P00AtanDown ^ 2)) = N3.frac (-1507133306772451558561) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1507133306772451558561) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G006082P00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G006082P00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G006082P00AtanH5_exact : hsum (-q11EdgeS002G006082P00AtanDown ^ 2) 5 1 = q11EdgeS002G006082P00AtanH5 := by
  have hBridge1 : q11EdgeS002G006082P00AtanDown = N3.frac (38821814831) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (38821814831 : Int) * (38821814831 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1507133306772451558561 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G006082P00AtanDown * q11EdgeS002G006082P00AtanDown) = N3.frac (1507133306772451558561) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G006082P00AtanDown ^ 2) = (q11EdgeS002G006082P00AtanDown * q11EdgeS002G006082P00AtanDown) := pow_two q11EdgeS002G006082P00AtanDown
  have hBridge8 : (q11EdgeS002G006082P00AtanDown ^ 2) = N3.frac (1507133306772451558561) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G006082P00AtanDown ^ 2)) = N3.frac (-1507133306772451558561) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1507133306772451558561) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G006082P00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G006082P00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1507133306772451558561 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G006082P00AtanDown ^ 2)) * q11EdgeS002G006082P00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G006082P00AtanDown ^ 2)) * q11EdgeS002G006082P00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G006082P00AtanDown ^ 2)) * q11EdgeS002G006082P00AtanH6)) = q11EdgeS002G006082P00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G006082P00AtanDown ^ 2) 5 0 q11EdgeS002G006082P00AtanH6 q11EdgeS002G006082P00AtanH5 q11EdgeS002G006082P00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_59094def108ee0f4 : q11EdgeS002G006082P00AtanH4 = N3.frac (3310981804179278166414935) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS002G006082P00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G006082P00AtanH4_exact : hsum (-q11EdgeS002G006082P00AtanDown ^ 2) 4 2 = q11EdgeS002G006082P00AtanH4 := by
  have hBridge1 : q11EdgeS002G006082P00AtanDown = N3.frac (38821814831) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (38821814831 : Int) * (38821814831 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1507133306772451558561 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G006082P00AtanDown * q11EdgeS002G006082P00AtanDown) = N3.frac (1507133306772451558561) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G006082P00AtanDown ^ 2) = (q11EdgeS002G006082P00AtanDown * q11EdgeS002G006082P00AtanDown) := pow_two q11EdgeS002G006082P00AtanDown
  have hBridge8 : (q11EdgeS002G006082P00AtanDown ^ 2) = N3.frac (1507133306772451558561) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G006082P00AtanDown ^ 2)) = N3.frac (-1507133306772451558561) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1507133306772451558561) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G006082P00AtanH4 = N3.frac (3310981804179278166414935) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_59094def108ee0f4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G006082P00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1507133306772451558561 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-1507133306772451558561 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G006082P00AtanDown ^ 2)) * q11EdgeS002G006082P00AtanH5) = N3.frac (-1507133306772451558561) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-1507133306772451558561 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3310981804179278166414935 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G006082P00AtanDown ^ 2)) * q11EdgeS002G006082P00AtanH5)) = N3.frac (3310981804179278166414935) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3310981804179278166414935 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3310981804179278166414935 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G006082P00AtanDown ^ 2)) * q11EdgeS002G006082P00AtanH5)) = q11EdgeS002G006082P00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G006082P00AtanDown ^ 2) 4 1 q11EdgeS002G006082P00AtanH5 q11EdgeS002G006082P00AtanH4 q11EdgeS002G006082P00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_adf15791bc675307 : q11EdgeS002G006082P00AtanH3 = N3.frac (9008110744298588874162764222489975190055040049919) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS002G006082P00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G006082P00AtanH3_exact : hsum (-q11EdgeS002G006082P00AtanDown ^ 2) 3 3 = q11EdgeS002G006082P00AtanH3 := by
  have hBridge1 : q11EdgeS002G006082P00AtanDown = N3.frac (38821814831) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (38821814831 : Int) * (38821814831 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1507133306772451558561 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G006082P00AtanDown * q11EdgeS002G006082P00AtanDown) = N3.frac (1507133306772451558561) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G006082P00AtanDown ^ 2) = (q11EdgeS002G006082P00AtanDown * q11EdgeS002G006082P00AtanDown) := pow_two q11EdgeS002G006082P00AtanDown
  have hBridge8 : (q11EdgeS002G006082P00AtanDown ^ 2) = N3.frac (1507133306772451558561) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G006082P00AtanDown ^ 2)) = N3.frac (-1507133306772451558561) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1507133306772451558561) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G006082P00AtanH3 = N3.frac (9008110744298588874162764222489975190055040049919) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_adf15791bc675307
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G006082P00AtanH4 = N3.frac (3310981804179278166414935) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_59094def108ee0f4
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-1507133306772451558561 : Int) * (3310981804179278166414935 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-4990090955196133174647954277432284866577508535 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G006082P00AtanDown ^ 2)) * q11EdgeS002G006082P00AtanH4) = N3.frac (-4990090955196133174647954277432284866577508535) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-4990090955196133174647954277432284866577508535 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9008110744298588874162764222489975190055040049919 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G006082P00AtanDown ^ 2)) * q11EdgeS002G006082P00AtanH4)) = N3.frac (9008110744298588874162764222489975190055040049919) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9008110744298588874162764222489975190055040049919 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9008110744298588874162764222489975190055040049919 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G006082P00AtanDown ^ 2)) * q11EdgeS002G006082P00AtanH4)) = q11EdgeS002G006082P00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G006082P00AtanDown ^ 2) 3 2 q11EdgeS002G006082P00AtanH4 q11EdgeS002G006082P00AtanH3 q11EdgeS002G006082P00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_50ac295889d6b981 : q11EdgeS002G006082P00AtanH2 = N3.frac (19063758754634306908343266852505215367255974163175546204029781114412615717) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS002G006082P00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G006082P00AtanH2_exact : hsum (-q11EdgeS002G006082P00AtanDown ^ 2) 2 4 = q11EdgeS002G006082P00AtanH2 := by
  have hBridge1 : q11EdgeS002G006082P00AtanDown = N3.frac (38821814831) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (38821814831 : Int) * (38821814831 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1507133306772451558561 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G006082P00AtanDown * q11EdgeS002G006082P00AtanDown) = N3.frac (1507133306772451558561) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G006082P00AtanDown ^ 2) = (q11EdgeS002G006082P00AtanDown * q11EdgeS002G006082P00AtanDown) := pow_two q11EdgeS002G006082P00AtanDown
  have hBridge8 : (q11EdgeS002G006082P00AtanDown ^ 2) = N3.frac (1507133306772451558561) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G006082P00AtanDown ^ 2)) = N3.frac (-1507133306772451558561) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1507133306772451558561) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G006082P00AtanH2 = N3.frac (19063758754634306908343266852505215367255974163175546204029781114412615717) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_50ac295889d6b981
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G006082P00AtanH3 = N3.frac (9008110744298588874162764222489975190055040049919) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_adf15791bc675307
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-1507133306772451558561 : Int) * (9008110744298588874162764222489975190055040049919 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-13576423733827182085175279545339837387699981536153065376147206791806559 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G006082P00AtanDown ^ 2)) * q11EdgeS002G006082P00AtanH3) = N3.frac (-13576423733827182085175279545339837387699981536153065376147206791806559) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-13576423733827182085175279545339837387699981536153065376147206791806559 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19063758754634306908343266852505215367255974163175546204029781114412615717 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G006082P00AtanDown ^ 2)) * q11EdgeS002G006082P00AtanH3)) = N3.frac (19063758754634306908343266852505215367255974163175546204029781114412615717) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19063758754634306908343266852505215367255974163175546204029781114412615717 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19063758754634306908343266852505215367255974163175546204029781114412615717 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G006082P00AtanDown ^ 2)) * q11EdgeS002G006082P00AtanH3)) = q11EdgeS002G006082P00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G006082P00AtanDown ^ 2) 2 3 q11EdgeS002G006082P00AtanH3 q11EdgeS002G006082P00AtanH2 q11EdgeS002G006082P00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_66cbae62b523e337 : q11EdgeS002G006082P00AtanH1 = N3.frac (9608241133949909259851826132874952789081868311219689299752485676109889081930016877676273563667643) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS002G006082P00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G006082P00AtanH1_exact : hsum (-q11EdgeS002G006082P00AtanDown ^ 2) 1 5 = q11EdgeS002G006082P00AtanH1 := by
  have hBridge1 : q11EdgeS002G006082P00AtanDown = N3.frac (38821814831) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (38821814831 : Int) * (38821814831 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1507133306772451558561 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G006082P00AtanDown * q11EdgeS002G006082P00AtanDown) = N3.frac (1507133306772451558561) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G006082P00AtanDown ^ 2) = (q11EdgeS002G006082P00AtanDown * q11EdgeS002G006082P00AtanDown) := pow_two q11EdgeS002G006082P00AtanDown
  have hBridge8 : (q11EdgeS002G006082P00AtanDown ^ 2) = N3.frac (1507133306772451558561) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G006082P00AtanDown ^ 2)) = N3.frac (-1507133306772451558561) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1507133306772451558561) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G006082P00AtanH1 = N3.frac (9608241133949909259851826132874952789081868311219689299752485676109889081930016877676273563667643) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_66cbae62b523e337
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G006082P00AtanH2 = N3.frac (19063758754634306908343266852505215367255974163175546204029781114412615717) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_50ac295889d6b981
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1507133306772451558561 : Int) * (19063758754634306908343266852505215367255974163175546204029781114412615717 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-28731625771384275953838205507206165473302483006615189657018452931766321494357478872637414503237 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G006082P00AtanDown ^ 2)) * q11EdgeS002G006082P00AtanH2) = N3.frac (-28731625771384275953838205507206165473302483006615189657018452931766321494357478872637414503237) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-28731625771384275953838205507206165473302483006615189657018452931766321494357478872637414503237 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9608241133949909259851826132874952789081868311219689299752485676109889081930016877676273563667643 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G006082P00AtanDown ^ 2)) * q11EdgeS002G006082P00AtanH2)) = N3.frac (9608241133949909259851826132874952789081868311219689299752485676109889081930016877676273563667643) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9608241133949909259851826132874952789081868311219689299752485676109889081930016877676273563667643 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9608241133949909259851826132874952789081868311219689299752485676109889081930016877676273563667643 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G006082P00AtanDown ^ 2)) * q11EdgeS002G006082P00AtanH2)) = q11EdgeS002G006082P00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G006082P00AtanDown ^ 2) 1 4 q11EdgeS002G006082P00AtanH2 q11EdgeS002G006082P00AtanH1 q11EdgeS002G006082P00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_6d32adee3d863222 : q11EdgeS002G006082P00AtanH0 = N3.frac (8723307993879962693694849919440193705492618856964226702776357350604314135423834022324897965950418003823194392631684174437) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS002G006082P00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G006082P00AtanH0_exact : hsum (-q11EdgeS002G006082P00AtanDown ^ 2) 0 6 = q11EdgeS002G006082P00AtanH0 := by
  have hBridge1 : q11EdgeS002G006082P00AtanDown = N3.frac (38821814831) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (38821814831 : Int) * (38821814831 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1507133306772451558561 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G006082P00AtanDown * q11EdgeS002G006082P00AtanDown) = N3.frac (1507133306772451558561) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G006082P00AtanDown ^ 2) = (q11EdgeS002G006082P00AtanDown * q11EdgeS002G006082P00AtanDown) := pow_two q11EdgeS002G006082P00AtanDown
  have hBridge8 : (q11EdgeS002G006082P00AtanDown ^ 2) = N3.frac (1507133306772451558561) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G006082P00AtanDown ^ 2)) = N3.frac (-1507133306772451558561) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1507133306772451558561) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G006082P00AtanH0 = N3.frac (8723307993879962693694849919440193705492618856964226702776357350604314135423834022324897965950418003823194392631684174437) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_6d32adee3d863222
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G006082P00AtanH1 = N3.frac (9608241133949909259851826132874952789081868311219689299752485676109889081930016877676273563667643) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_66cbae62b523e337
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1507133306772451558561 : Int) * (9608241133949909259851826132874952789081868311219689299752485676109889081930016877676273563667643 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-14480900232477016420150013167654091921864123654190750307856194721217124623387402862329718732860888682083430498755341723 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G006082P00AtanDown ^ 2)) * q11EdgeS002G006082P00AtanH1) = N3.frac (-14480900232477016420150013167654091921864123654190750307856194721217124623387402862329718732860888682083430498755341723) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-14480900232477016420150013167654091921864123654190750307856194721217124623387402862329718732860888682083430498755341723 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8723307993879962693694849919440193705492618856964226702776357350604314135423834022324897965950418003823194392631684174437 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G006082P00AtanDown ^ 2)) * q11EdgeS002G006082P00AtanH1)) = N3.frac (8723307993879962693694849919440193705492618856964226702776357350604314135423834022324897965950418003823194392631684174437) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8723307993879962693694849919440193705492618856964226702776357350604314135423834022324897965950418003823194392631684174437 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8723307993879962693694849919440193705492618856964226702776357350604314135423834022324897965950418003823194392631684174437 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G006082P00AtanDown ^ 2)) * q11EdgeS002G006082P00AtanH1)) = q11EdgeS002G006082P00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G006082P00AtanDown ^ 2) 0 5 q11EdgeS002G006082P00AtanH1 q11EdgeS002G006082P00AtanH0 q11EdgeS002G006082P00AtanH1_exact hBridge33
theorem q11EdgeS002G006082P00AtanP0_exact : (q11EdgeS002G006082P00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G006082P00AtanP0 := by
  have hBridge1 : q11EdgeS002G006082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G006082P00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_988a28156ec190bf : q11EdgeS002G006082P00AtanP1 = N3.frac (1507133306772451558561) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS002G006082P00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G006082P00AtanP1_exact : (q11EdgeS002G006082P00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G006082P00AtanP1 := by
  have hBridge1 : q11EdgeS002G006082P00AtanP1 = N3.frac (1507133306772451558561) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_988a28156ec190bf
  have hBridge2 : q11EdgeS002G006082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G006082P00AtanDown = N3.frac (38821814831) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (38821814831 : Int) * (38821814831 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1507133306772451558561 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G006082P00AtanDown * q11EdgeS002G006082P00AtanDown) = N3.frac (1507133306772451558561) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G006082P00AtanDown ^ 2) = (q11EdgeS002G006082P00AtanDown * q11EdgeS002G006082P00AtanDown) := pow_two q11EdgeS002G006082P00AtanDown
  have hBridge10 : (q11EdgeS002G006082P00AtanDown ^ 2) = N3.frac (1507133306772451558561) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1507133306772451558561 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1507133306772451558561 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G006082P00AtanP0 * (q11EdgeS002G006082P00AtanDown ^ 2)) = N3.frac (1507133306772451558561) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1507133306772451558561 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (1507133306772451558561 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G006082P00AtanP0 * (q11EdgeS002G006082P00AtanDown ^ 2)) = q11EdgeS002G006082P00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G006082P00AtanDown ^ 2) 0 q11EdgeS002G006082P00AtanP0 q11EdgeS002G006082P00AtanP1 q11EdgeS002G006082P00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_0fc835acbc64804d : q11EdgeS002G006082P00AtanP2 = N3.frac (2271450804382864578954466475655318012390721) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS002G006082P00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G006082P00AtanP2_exact : (q11EdgeS002G006082P00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G006082P00AtanP2 := by
  have hBridge1 : q11EdgeS002G006082P00AtanP2 = N3.frac (2271450804382864578954466475655318012390721) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_0fc835acbc64804d
  have hBridge2 : q11EdgeS002G006082P00AtanP1 = N3.frac (1507133306772451558561) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_988a28156ec190bf
  have hBridge3 : q11EdgeS002G006082P00AtanDown = N3.frac (38821814831) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (38821814831 : Int) * (38821814831 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1507133306772451558561 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G006082P00AtanDown * q11EdgeS002G006082P00AtanDown) = N3.frac (1507133306772451558561) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G006082P00AtanDown ^ 2) = (q11EdgeS002G006082P00AtanDown * q11EdgeS002G006082P00AtanDown) := pow_two q11EdgeS002G006082P00AtanDown
  have hBridge10 : (q11EdgeS002G006082P00AtanDown ^ 2) = N3.frac (1507133306772451558561) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1507133306772451558561 : Int) * (1507133306772451558561 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (2271450804382864578954466475655318012390721 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G006082P00AtanP1 * (q11EdgeS002G006082P00AtanDown ^ 2)) = N3.frac (2271450804382864578954466475655318012390721) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2271450804382864578954466475655318012390721 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (2271450804382864578954466475655318012390721 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G006082P00AtanP1 * (q11EdgeS002G006082P00AtanDown ^ 2)) = q11EdgeS002G006082P00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G006082P00AtanDown ^ 2) 1 q11EdgeS002G006082P00AtanP1 q11EdgeS002G006082P00AtanP2 q11EdgeS002G006082P00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_0b78b8c4ef908ccd : q11EdgeS002G006082P00AtanP3 = N3.frac (3423379161980491696670123956695746621467951466952935146144512481) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS002G006082P00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G006082P00AtanP3_exact : (q11EdgeS002G006082P00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G006082P00AtanP3 := by
  have hBridge1 : q11EdgeS002G006082P00AtanP3 = N3.frac (3423379161980491696670123956695746621467951466952935146144512481) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_0b78b8c4ef908ccd
  have hBridge2 : q11EdgeS002G006082P00AtanP2 = N3.frac (2271450804382864578954466475655318012390721) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_0fc835acbc64804d
  have hBridge3 : q11EdgeS002G006082P00AtanDown = N3.frac (38821814831) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (38821814831 : Int) * (38821814831 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1507133306772451558561 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G006082P00AtanDown * q11EdgeS002G006082P00AtanDown) = N3.frac (1507133306772451558561) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G006082P00AtanDown ^ 2) = (q11EdgeS002G006082P00AtanDown * q11EdgeS002G006082P00AtanDown) := pow_two q11EdgeS002G006082P00AtanDown
  have hBridge10 : (q11EdgeS002G006082P00AtanDown ^ 2) = N3.frac (1507133306772451558561) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2271450804382864578954466475655318012390721 : Int) * (1507133306772451558561 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (3423379161980491696670123956695746621467951466952935146144512481 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G006082P00AtanP2 * (q11EdgeS002G006082P00AtanDown ^ 2)) = N3.frac (3423379161980491696670123956695746621467951466952935146144512481) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3423379161980491696670123956695746621467951466952935146144512481 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (3423379161980491696670123956695746621467951466952935146144512481 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G006082P00AtanP2 * (q11EdgeS002G006082P00AtanDown ^ 2)) = q11EdgeS002G006082P00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G006082P00AtanDown ^ 2) 2 q11EdgeS002G006082P00AtanP2 q11EdgeS002G006082P00AtanP3 q11EdgeS002G006082P00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_ba9bbdc0b579d44a : q11EdgeS002G006082P00AtanP4 = N3.frac (5159488756731562527525073996854617945986017816868796105572073288520675162085966899841) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS002G006082P00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G006082P00AtanP4_exact : (q11EdgeS002G006082P00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G006082P00AtanP4 := by
  have hBridge1 : q11EdgeS002G006082P00AtanP4 = N3.frac (5159488756731562527525073996854617945986017816868796105572073288520675162085966899841) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_ba9bbdc0b579d44a
  have hBridge2 : q11EdgeS002G006082P00AtanP3 = N3.frac (3423379161980491696670123956695746621467951466952935146144512481) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_0b78b8c4ef908ccd
  have hBridge3 : q11EdgeS002G006082P00AtanDown = N3.frac (38821814831) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (38821814831 : Int) * (38821814831 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1507133306772451558561 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G006082P00AtanDown * q11EdgeS002G006082P00AtanDown) = N3.frac (1507133306772451558561) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G006082P00AtanDown ^ 2) = (q11EdgeS002G006082P00AtanDown * q11EdgeS002G006082P00AtanDown) := pow_two q11EdgeS002G006082P00AtanDown
  have hBridge10 : (q11EdgeS002G006082P00AtanDown ^ 2) = N3.frac (1507133306772451558561) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3423379161980491696670123956695746621467951466952935146144512481 : Int) * (1507133306772451558561 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (5159488756731562527525073996854617945986017816868796105572073288520675162085966899841 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G006082P00AtanP3 * (q11EdgeS002G006082P00AtanDown ^ 2)) = N3.frac (5159488756731562527525073996854617945986017816868796105572073288520675162085966899841) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5159488756731562527525073996854617945986017816868796105572073288520675162085966899841 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (5159488756731562527525073996854617945986017816868796105572073288520675162085966899841 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G006082P00AtanP3 * (q11EdgeS002G006082P00AtanDown ^ 2)) = q11EdgeS002G006082P00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G006082P00AtanDown ^ 2) 3 q11EdgeS002G006082P00AtanP3 q11EdgeS002G006082P00AtanP4 q11EdgeS002G006082P00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_8a4c82409589703f : q11EdgeS002G006082P00AtanP5 = N3.frac (7776037351188124718169832425461701817178039706219471219384980065199332114620621308989243631994837833088801) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS002G006082P00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G006082P00AtanP5_exact : (q11EdgeS002G006082P00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G006082P00AtanP5 := by
  have hBridge1 : q11EdgeS002G006082P00AtanP5 = N3.frac (7776037351188124718169832425461701817178039706219471219384980065199332114620621308989243631994837833088801) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_8a4c82409589703f
  have hBridge2 : q11EdgeS002G006082P00AtanP4 = N3.frac (5159488756731562527525073996854617945986017816868796105572073288520675162085966899841) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_ba9bbdc0b579d44a
  have hBridge3 : q11EdgeS002G006082P00AtanDown = N3.frac (38821814831) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (38821814831 : Int) * (38821814831 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1507133306772451558561 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G006082P00AtanDown * q11EdgeS002G006082P00AtanDown) = N3.frac (1507133306772451558561) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G006082P00AtanDown ^ 2) = (q11EdgeS002G006082P00AtanDown * q11EdgeS002G006082P00AtanDown) := pow_two q11EdgeS002G006082P00AtanDown
  have hBridge10 : (q11EdgeS002G006082P00AtanDown ^ 2) = N3.frac (1507133306772451558561) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5159488756731562527525073996854617945986017816868796105572073288520675162085966899841 : Int) * (1507133306772451558561 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (7776037351188124718169832425461701817178039706219471219384980065199332114620621308989243631994837833088801 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G006082P00AtanP4 * (q11EdgeS002G006082P00AtanDown ^ 2)) = N3.frac (7776037351188124718169832425461701817178039706219471219384980065199332114620621308989243631994837833088801) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7776037351188124718169832425461701817178039706219471219384980065199332114620621308989243631994837833088801 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (7776037351188124718169832425461701817178039706219471219384980065199332114620621308989243631994837833088801 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G006082P00AtanP4 * (q11EdgeS002G006082P00AtanDown ^ 2)) = q11EdgeS002G006082P00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G006082P00AtanDown ^ 2) 4 q11EdgeS002G006082P00AtanP4 q11EdgeS002G006082P00AtanP5 q11EdgeS002G006082P00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_1256c6b9fa2a74fb : q11EdgeS002G006082P00AtanP6 = N3.frac (11719524886682253605789434856517229168649833001728443074335509400947175966137287418265965098886736521435957652381998309164775361) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS002G006082P00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G006082P00AtanP6_exact : (q11EdgeS002G006082P00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G006082P00AtanP6 := by
  have hBridge1 : q11EdgeS002G006082P00AtanP6 = N3.frac (11719524886682253605789434856517229168649833001728443074335509400947175966137287418265965098886736521435957652381998309164775361) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_1256c6b9fa2a74fb
  have hBridge2 : q11EdgeS002G006082P00AtanP5 = N3.frac (7776037351188124718169832425461701817178039706219471219384980065199332114620621308989243631994837833088801) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_8a4c82409589703f
  have hBridge3 : q11EdgeS002G006082P00AtanDown = N3.frac (38821814831) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (38821814831 : Int) * (38821814831 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1507133306772451558561 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G006082P00AtanDown * q11EdgeS002G006082P00AtanDown) = N3.frac (1507133306772451558561) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G006082P00AtanDown ^ 2) = (q11EdgeS002G006082P00AtanDown * q11EdgeS002G006082P00AtanDown) := pow_two q11EdgeS002G006082P00AtanDown
  have hBridge10 : (q11EdgeS002G006082P00AtanDown ^ 2) = N3.frac (1507133306772451558561) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7776037351188124718169832425461701817178039706219471219384980065199332114620621308989243631994837833088801 : Int) * (1507133306772451558561 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (11719524886682253605789434856517229168649833001728443074335509400947175966137287418265965098886736521435957652381998309164775361 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G006082P00AtanP5 * (q11EdgeS002G006082P00AtanDown ^ 2)) = N3.frac (11719524886682253605789434856517229168649833001728443074335509400947175966137287418265965098886736521435957652381998309164775361) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (11719524886682253605789434856517229168649833001728443074335509400947175966137287418265965098886736521435957652381998309164775361 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (11719524886682253605789434856517229168649833001728443074335509400947175966137287418265965098886736521435957652381998309164775361 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G006082P00AtanP5 * (q11EdgeS002G006082P00AtanDown ^ 2)) = q11EdgeS002G006082P00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G006082P00AtanDown ^ 2) 5 q11EdgeS002G006082P00AtanP5 q11EdgeS002G006082P00AtanP6 q11EdgeS002G006082P00AtanP5_exact hBridge19
def q11EdgeS002G006082P00AtanSeries : QI := ⟨((1330577129307486956606588155870404100734036184769040392671392858763795195721903072783263526926736863627632183344591755102277006212400604837183529139448271769 : Rat) / (45045 * 2 ^ 507)), ((1330577129324655534796743847154125534870013470236369024590008777904220927516747907340489779872742316404986983323738011399419262776057450636033583314834861159 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS002G006082P00AtanShifted : QI := ⟨((1330577129307486956606588155870404100734036184769040392671392858763795195721903072783263526926736863627632183344591755102277006212400604837183529139448271769 : Rat) / (45045 * 2 ^ 507)), ((1330577129324655534796743847154125534870013470236369024590008777904220927516747907340489779872742316404986983323738011399419262776057450636033583314834861159 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS002G006082P00AtanPositive : QI := ⟨((540084462797256098471997375421783151435845575935296954527022411350950794789117244873018757499372739667853533820219305981553537998435967092229065796237798067944730706351221 : Rat) / (859165191650390625 * 2 ^ 507)), ((540084462797583563115180580348095363977010232166208822095191796295053883892775935225454748308542442857420596518903832082910306389149343129330059460424211073950128454462347 : Rat) / (859165191650390625 * 2 ^ 507))⟩
def q11EdgeS002G006082P00AtanValue : QI := ⟨((824796936597 : Rat) / 549755813888), ((412398468299 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_a1497377804cdcba : q11EdgeS002G006082P00AtanSeries.lo = N3.frac (1330577129307486956606588155870404100734036184769040392671392858763795195721903072783263526926736863627632183344591755102277006212400604837183529139448271769) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G006082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b2ea0f3d4ab26d2f : q11EdgeS002G006082P00AtanSeries.hi = N3.frac (1330577129324655534796743847154125534870013470236369024590008777904220927516747907340489779872742316404986983323738011399419262776057450636033583314834861159) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G006082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G006082P00AtanSeries_exact : atser q11EdgeS002G006082P00AtanRatio = q11EdgeS002G006082P00AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G006082P00AtanRatio q11EdgeS002G006082P00AtanDown q11EdgeS002G006082P00AtanUp q11EdgeS002G006082P00AtanH0 q11EdgeS002G006082P00AtanP6 q11EdgeS002G006082P00AtanSeries
    q11EdgeS002G006082P00AtanDown_exact q11EdgeS002G006082P00AtanUp_exact q11EdgeS002G006082P00AtanH0_exact q11EdgeS002G006082P00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G006082P00AtanDown = N3.frac (38821814831) (549755813888) := rfl
  have hBridge5 : q11EdgeS002G006082P00AtanUp = N3.frac (77643629663) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G006082P00AtanH0 = N3.frac (8723307993879962693694849919440193705492618856964226702776357350604314135423834022324897965950418003823194392631684174437) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_6d32adee3d863222
  have hBridge7 : q11EdgeS002G006082P00AtanP6 = N3.frac (11719524886682253605789434856517229168649833001728443074335509400947175966137287418265965098886736521435957652381998309164775361) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_1256c6b9fa2a74fb
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (38821814831 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 38821814831 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G006082P00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (38821814831 : Int) * (8723307993879962693694849919440193705492618856964226702776357350604314135423834022324897965950418003823194392631684174437 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (338654647652189992935809434790842467213406196902324083846289418669846429315179942118775108955095670671472702773664753803666317675147 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G006082P00AtanDown * q11EdgeS002G006082P00AtanH0) = N3.frac (338654647652189992935809434790842467213406196902324083846289418669846429315179942118775108955095670671472702773664753803666317675147) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (38821814831 : Int) * (11719524886682253605789434856517229168649833001728443074335509400947175966137287418265965098886736521435957652381998309164775361 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (454973225058074707417739509575848924346515887072174519977777514331631001369755298476547344178489489477071810205931404436149999332453178991 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G006082P00AtanDown * q11EdgeS002G006082P00AtanP6) = N3.frac (454973225058074707417739509575848924346515887072174519977777514331631001369755298476547344178489489477071810205931404436149999332453178991) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (454973225058074707417739509575848924346515887072174519977777514331631001369755298476547344178489489477071810205931404436149999332453178991 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (454973225058074707417739509575848924346515887072174519977777514331631001369755298476547344178489489477071810205931404436149999332453178991 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G006082P00AtanDown * q11EdgeS002G006082P00AtanP6) / (13 : Rat)) = N3.frac (454973225058074707417739509575848924346515887072174519977777514331631001369755298476547344178489489477071810205931404436149999332453178991) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((338654647652189992935809434790842467213406196902324083846289418669846429315179942118775108955095670671472702773664753803666317675147 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (454973225058074707417739509575848924346515887072174519977777514331631001369755298476547344178489489477071810205931404436149999332453178991 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1330577129307486956606588155870404100734036184769040392671392858763795195721903072783263526926736863627632183344591755102277006212400604837183529139448271769 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G006082P00AtanDown * q11EdgeS002G006082P00AtanH0) - ((q11EdgeS002G006082P00AtanDown * q11EdgeS002G006082P00AtanP6) / (13 : Rat))) = N3.frac (1330577129307486956606588155870404100734036184769040392671392858763795195721903072783263526926736863627632183344591755102277006212400604837183529139448271769) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((338654647652189992935809434790842467213406196902324083846289418669846429315179942118775108955095670671472702773664753803666317675147 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (454973225058074707417739509575848924346515887072174519977777514331631001369755298476547344178489489477071810205931404436149999332453178991 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1330577129307490109571037808328126505668837545402086114026490268933218641720077390986103019330955306100727340276753831209921733317033347356678903039978679399 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G006082P00AtanDown * q11EdgeS002G006082P00AtanH0) + ((q11EdgeS002G006082P00AtanDown * q11EdgeS002G006082P00AtanP6) / (13 : Rat))) = N3.frac (1330577129307490109571037808328126505668837545402086114026490268933218641720077390986103019330955306100727340276753831209921733317033347356678903039978679399) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((77643629663 : Int) * 549755813888 - (38821814831 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS002G006082P00AtanUp - q11EdgeS002G006082P00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((1330577129307490109571037808328126505668837545402086114026490268933218641720077390986103019330955306100727340276753831209921733317033347356678903039978679399 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 507 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1330577129324655534796743847154125534870013470236369024590008777904220927516747907340489779872742316404986983323738011399419262776057450636033583314834861159 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G006082P00AtanDown * q11EdgeS002G006082P00AtanH0) + ((q11EdgeS002G006082P00AtanDown * q11EdgeS002G006082P00AtanP6) / (13 : Rat))) + (q11EdgeS002G006082P00AtanUp - q11EdgeS002G006082P00AtanDown)) = N3.frac (1330577129324655534796743847154125534870013470236369024590008777904220927516747907340489779872742316404986983323738011399419262776057450636033583314834861159) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G006082P00AtanSeries.lo = N3.frac (1330577129307486956606588155870404100734036184769040392671392858763795195721903072783263526926736863627632183344591755102277006212400604837183529139448271769) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a1497377804cdcba
  have hBridge52 : q11EdgeS002G006082P00AtanSeries.hi = N3.frac (1330577129324655534796743847154125534870013470236369024590008777904220927516747907340489779872742316404986983323738011399419262776057450636033583314834861159) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b2ea0f3d4ab26d2f
  have hInt53 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (1330577129307486956606588155870404100734036184769040392671392858763795195721903072783263526926736863627632183344591755102277006212400604837183529139448271769 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (1330577129307486956606588155870404100734036184769040392671392858763795195721903072783263526926736863627632183344591755102277006212400604837183529139448271769 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G006082P00AtanDown * q11EdgeS002G006082P00AtanH0) - ((q11EdgeS002G006082P00AtanDown * q11EdgeS002G006082P00AtanP6) / (13 : Rat))) = q11EdgeS002G006082P00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (1330577129324655534796743847154125534870013470236369024590008777904220927516747907340489779872742316404986983323738011399419262776057450636033583314834861159 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (1330577129324655534796743847154125534870013470236369024590008777904220927516747907340489779872742316404986983323738011399419262776057450636033583314834861159 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G006082P00AtanDown * q11EdgeS002G006082P00AtanH0) + ((q11EdgeS002G006082P00AtanDown * q11EdgeS002G006082P00AtanP6) / (13 : Rat))) + (q11EdgeS002G006082P00AtanUp - q11EdgeS002G006082P00AtanDown)) = q11EdgeS002G006082P00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_392b846e772c5cc2 : q11EdgeS002G006082P00AtanShifted.lo = N3.frac (1330577129307486956606588155870404100734036184769040392671392858763795195721903072783263526926736863627632183344591755102277006212400604837183529139448271769) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G006082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e704f17546c4080c : q11EdgeS002G006082P00AtanShifted.hi = N3.frac (1330577129324655534796743847154125534870013470236369024590008777904220927516747907340489779872742316404986983323738011399419262776057450636033583314834861159) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G006082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G006082P00AtanShifted_exact : atanS q11EdgeS002G006082P00AtanReduced = q11EdgeS002G006082P00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G006082P00AtanReduced q11EdgeS002G006082P00AtanRatio q11EdgeS002G006082P00AtanIndex q11EdgeS002G006082P00AtanSeries q11EdgeS002G006082P00AtanShifted
    q11EdgeS002G006082P00AtanIndex_exact q11EdgeS002G006082P00AtanRatio_exact q11EdgeS002G006082P00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G006082P00AtanSeries.lo = N3.frac (1330577129307486956606588155870404100734036184769040392671392858763795195721903072783263526926736863627632183344591755102277006212400604837183529139448271769) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a1497377804cdcba
  have hBridge5 : q11EdgeS002G006082P00AtanSeries.hi = N3.frac (1330577129324655534796743847154125534870013470236369024590008777904220927516747907340489779872742316404986983323738011399419262776057450636033583314834861159) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b2ea0f3d4ab26d2f
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (1330577129307486956606588155870404100734036184769040392671392858763795195721903072783263526926736863627632183344591755102277006212400604837183529139448271769 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1330577129307486956606588155870404100734036184769040392671392858763795195721903072783263526926736863627632183344591755102277006212400604837183529139448271769 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G006082P00AtanSeries.lo) = N3.frac (1330577129307486956606588155870404100734036184769040392671392858763795195721903072783263526926736863627632183344591755102277006212400604837183529139448271769) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (1330577129324655534796743847154125534870013470236369024590008777904220927516747907340489779872742316404986983323738011399419262776057450636033583314834861159 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1330577129324655534796743847154125534870013470236369024590008777904220927516747907340489779872742316404986983323738011399419262776057450636033583314834861159 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G006082P00AtanSeries.hi) = N3.frac (1330577129324655534796743847154125534870013470236369024590008777904220927516747907340489779872742316404986983323738011399419262776057450636033583314834861159) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G006082P00AtanShifted.lo = N3.frac (1330577129307486956606588155870404100734036184769040392671392858763795195721903072783263526926736863627632183344591755102277006212400604837183529139448271769) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_392b846e772c5cc2
  have hBridge17 : q11EdgeS002G006082P00AtanShifted.hi = N3.frac (1330577129324655534796743847154125534870013470236369024590008777904220927516747907340489779872742316404986983323738011399419262776057450636033583314834861159) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e704f17546c4080c
  have hInt18 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (1330577129307486956606588155870404100734036184769040392671392858763795195721903072783263526926736863627632183344591755102277006212400604837183529139448271769 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (1330577129307486956606588155870404100734036184769040392671392858763795195721903072783263526926736863627632183344591755102277006212400604837183529139448271769 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G006082P00AtanSeries.lo) = q11EdgeS002G006082P00AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (1330577129324655534796743847154125534870013470236369024590008777904220927516747907340489779872742316404986983323738011399419262776057450636033583314834861159 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (1330577129324655534796743847154125534870013470236369024590008777904220927516747907340489779872742316404986983323738011399419262776057450636033583314834861159 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G006082P00AtanSeries.hi) = q11EdgeS002G006082P00AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G006082P00AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_5e1f6fdf0546c2c5 : q11EdgeS002G006082P00AtanPositive.lo = N3.frac (540084462797256098471997375421783151435845575935296954527022411350950794789117244873018757499372739667853533820219305981553537998435967092229065796237798067944730706351221) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G006082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_499c59e715c7a554 : q11EdgeS002G006082P00AtanPositive.hi = N3.frac (540084462797583563115180580348095363977010232166208822095191796295053883892775935225454748308542442857420596518903832082910306389149343129330059460424211073950128454462347) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G006082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G006082P00AtanPositive_exact : atanP q11EdgeS002G006082P00AtanMagnitude = q11EdgeS002G006082P00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G006082P00AtanMagnitude q11EdgeS002G006082P00AtanReduced q11EdgeS002G006082P00AtanShifted q11EdgeS002G006082P00AtanPositive
    q11EdgeS002G006082P00AtanReduced_exact q11EdgeS002G006082P00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G006082P00AtanMagnitude = N3.frac (897763871528217402573) (63396915325000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (63396915325000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 63396915324999999999 rfl
  have hInt7 : (1 : Int) * 63396915325000000000 < (897763871528217402573 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 834366956203217402572 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G006082P00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G006082P00AtanShifted.lo = N3.frac (1330577129307486956606588155870404100734036184769040392671392858763795195721903072783263526926736863627632183344591755102277006212400604837183529139448271769) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_392b846e772c5cc2
  have hBridge24 : q11EdgeS002G006082P00AtanShifted.hi = N3.frac (1330577129324655534796743847154125534870013470236369024590008777904220927516747907340489779872742316404986983323738011399419262776057450636033583314834861159) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e704f17546c4080c
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (1330577129324655534796743847154125534870013470236369024590008777904220927516747907340489779872742316404986983323738011399419262776057450636033583314834861159 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (540084462797256098471997375421783151435845575935296954527022411350950794789117244873018757499372739667853533820219305981553537998435967092229065796237798067944730706351221 : Int) * 100000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G006082P00AtanShifted.hi) = N3.frac (540084462797256098471997375421783151435845575935296954527022411350950794789117244873018757499372739667853533820219305981553537998435967092229065796237798067944730706351221) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (1330577129307486956606588155870404100734036184769040392671392858763795195721903072783263526926736863627632183344591755102277006212400604837183529139448271769 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (540084462797583563115180580348095363977010232166208822095191796295053883892775935225454748308542442857420596518903832082910306389149343129330059460424211073950128454462347 : Int) * 200000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G006082P00AtanShifted.lo) = N3.frac (540084462797583563115180580348095363977010232166208822095191796295053883892775935225454748308542442857420596518903832082910306389149343129330059460424211073950128454462347) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G006082P00AtanPositive.lo = N3.frac (540084462797256098471997375421783151435845575935296954527022411350950794789117244873018757499372739667853533820219305981553537998435967092229065796237798067944730706351221) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_5e1f6fdf0546c2c5
  have hBridge46 : q11EdgeS002G006082P00AtanPositive.hi = N3.frac (540084462797583563115180580348095363977010232166208822095191796295053883892775935225454748308542442857420596518903832082910306389149343129330059460424211073950128454462347) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_499c59e715c7a554
  have hInt47 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (540084462797256098471997375421783151435845575935296954527022411350950794789117244873018757499372739667853533820219305981553537998435967092229065796237798067944730706351221 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (540084462797256098471997375421783151435845575935296954527022411350950794789117244873018757499372739667853533820219305981553537998435967092229065796237798067944730706351221 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G006082P00AtanShifted.hi) = q11EdgeS002G006082P00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (540084462797583563115180580348095363977010232166208822095191796295053883892775935225454748308542442857420596518903832082910306389149343129330059460424211073950128454462347 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (540084462797583563115180580348095363977010232166208822095191796295053883892775935225454748308542442857420596518903832082910306389149343129330059460424211073950128454462347 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G006082P00AtanShifted.lo) = q11EdgeS002G006082P00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G006082P00AtanValue_exact : atanI q11EdgeS002G006082P00AtanArgument = q11EdgeS002G006082P00AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G006082P00AtanArgument q11EdgeS002G006082P00AtanMagnitude q11EdgeS002G006082P00AtanPositive q11EdgeS002G006082P00AtanValue
    q11EdgeS002G006082P00AtanMagnitude_exact q11EdgeS002G006082P00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G006082P00AtanArgument = N3.frac (897763871528217402573) (63396915325000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (63396915325000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 63396915324999999999 rfl
  have hInt7 : (0 : Int) * 63396915325000000000 ≤ (897763871528217402573 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 897763871528217402573 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G006082P00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G006082P00AtanPositive.lo = N3.frac (540084462797256098471997375421783151435845575935296954527022411350950794789117244873018757499372739667853533820219305981553537998435967092229065796237798067944730706351221) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_5e1f6fdf0546c2c5
  have hBridge10 : q11EdgeS002G006082P00AtanPositive.hi = N3.frac (540084462797583563115180580348095363977010232166208822095191796295053883892775935225454748308542442857420596518903832082910306389149343129330059460424211073950128454462347) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_499c59e715c7a554
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1649593873194 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) ≤ (540084462797256098471997375421783151435845575935296954527022411350950794789117244873018757499372739667853533820219305981553537998435967092229065796237798067944730706351221 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 217355026454498038238576865022343896021128435945576399994680924551631039574449726304771595293086645023763562548179008624485885826310005595025459740109905742201263275114496 rfl
  have hInt13 : (540084462797256098471997375421783151435845575935296954527022411350950794789117244873018757499372739667853533820219305981553537998435967092229065796237798067944730706351221 : Int) * 1099511627776 < ((1649593873194 : Int)+1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 142630031974900669121638295850701035159532308595463281260872932078960627561899310132525527042900544328926111979472220376027276578742258882726453163365294257798736724885503 rfl
  have hBridge14 : (rdn q11EdgeS002G006082P00AtanPositive.lo) = N3.frac (1649593873194) 1099511627776 := root129_rdn_cert (1649593873194 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1649593873196 : Int)-1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) < (540084462797583563115180580348095363977010232166208822095191796295053883892775935225454748308542442857420596518903832082910306389149343129330059460424211073950128454462347 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 217421150890552001592484648073331544129836130078599803118661340634774798973344071305030213940759664216748595626467355012260771830563452933939225772246847210190240871350271 rfl
  have hInt17 : (540084462797583563115180580348095363977010232166208822095191796295053883892775935225454748308542442857420596518903832082910306389149343129330059460424211073950128454462347 : Int) * 1099511627776 ≤ (1649593873196 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 142563907538846705767730512799713387050824614462439878136892515995816868163004965132266908395227525135941078901183873988252390574488811543812687131228352789809759128649728 rfl
  have hBridge18 : (rup q11EdgeS002G006082P00AtanPositive.hi) = N3.frac (1649593873196) 1099511627776 := root129_rup_cert (1649593873196 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G006082P00AtanValue.lo = N3.frac (824796936597) (549755813888) := rfl
  have hBridge20 : q11EdgeS002G006082P00AtanValue.hi = N3.frac (412398468299) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1649593873194 : Int) * 549755813888 = (824796936597 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G006082P00AtanPositive.lo) = q11EdgeS002G006082P00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1649593873196 : Int) * 274877906944 = (412398468299 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G006082P00AtanPositive.hi) = q11EdgeS002G006082P00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G006082P00 : EV := ⟨⟨((-151366965785 : Rat) / 549755813888), ((-302733931567 : Rat) / 1099511627776)⟩, ⟨((1683798355487 : Rat) / 2199023255552), ((1683798355489 : Rat) / 2199023255552)⟩, ⟨((824796936597 : Rat) / 549755813888), ((412398468299 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS002G006082P00AtU_exact : edge q11EdgeS002G006082P00U q11EdgeS002G006082Y = q11EdgeS002G006082P00 := by
  refine q11Edge082_exact q11EdgeS002G006082P00U q11EdgeS002G006082Y q11EdgeS002G006082P00LogArgument q11EdgeS002G006082P00AtanArgument q11EdgeS002G006082P00LogValue q11EdgeS002G006082P00AtanValue q11EdgeS002G006082P00
    q11EdgeS002G006082P00LogArgument_exact q11EdgeS002G006082P00AtanArgument_exact q11EdgeS002G006082P00LogValue_exact q11EdgeS002G006082P00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G006082P00U = N3.frac (2693291614584652207719) (1255518204436151405000) := rfl
  have hBridge5 : q11EdgeS002G006082Y = N3.frac (38038149195000000) (251103640887230281) := rfl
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
  have hInt17 : 0 < (1255518204436151405000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1255518204436151404999 rfl
  have hInt18 : (0 : Int) * 1255518204436151405000 ≤ (2693291614584652207719 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2693291614584652207719 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G006082P00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (251103640887230281 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 251103640887230280 rfl
  have hInt22 : (0 : Int) * 251103640887230281 ≤ (38038149195000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 38038149195000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G006082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G006082P00LogValue.lo = N3.frac (1683798355487) (1099511627776) := rfl
  have hBridge25 : q11EdgeS002G006082P00LogValue.hi = N3.frac (1683798355489) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1683798355487 : Int) * (2199023255552 : Int) = (1683798355487 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G006082P00LogValue.lo) = N3.frac (1683798355487) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1683798355489 : Int) * (2199023255552 : Int) = (1683798355489 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G006082P00LogValue.hi) = N3.frac (1683798355489) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G006082P00AtanValue.lo = N3.frac (824796936597) (549755813888) := rfl
  have hBridge37 : q11EdgeS002G006082P00AtanValue.hi = N3.frac (412398468299) (274877906944) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1683798355487 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-515224900065 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G006082P00LogValue.lo) - (1 : Rat)) = N3.frac (-515224900065) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1255518204436151405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (552182745864797430228935770112000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (2693291614584652207719 : Int) * (-515224900065 : Int) * (552182745864797430228935770112000 : Int) = (-277530180594055986040960679320347 : Int) * 1255518204436151405000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS002G006082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G006082P00LogValue.lo) - (1 : Rat))) = N3.frac (-277530180594055986040960679320347) (552182745864797430228935770112000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (251103640887230281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2156963851034364961831780352 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (38038149195000000 : Int) * (824796936597 : Int) * (2156963851034364961831780352 : Int) = (490214827028994399834609375 : Int) * 251103640887230281 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS002G006082Y * q11EdgeS002G006082P00AtanValue.lo) = N3.frac (490214827028994399834609375) (2156963851034364961831780352) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (552182745864797430228935770112000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2156963851034364961831780352 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (552182745864797430228935770112000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-277530180594055986040960679320347 : Int) * 2156963851034364961831780352 + (490214827028994399834609375 : Int) * 552182745864797430228935770112000) * (552182745864797430228935770112000 : Int) = (-152035184874633419683300679320347 : Int) * 552182745864797430228935770112000 * 2156963851034364961831780352 := rfl
  have hBridge57 : ((q11EdgeS002G006082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G006082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS002G006082Y * q11EdgeS002G006082P00AtanValue.lo)) = N3.frac (-152035184874633419683300679320347) (552182745864797430228935770112000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1683798355489 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-515224900063 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G006082P00LogValue.hi) - (1 : Rat)) = N3.frac (-515224900063) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1255518204436151405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2760913729323987151144678850560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (2693291614584652207719 : Int) * (-515224900063 : Int) * (2760913729323987151144678850560000 : Int) = (-1387650902964893346975634092186297 : Int) * 1255518204436151405000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS002G006082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G006082P00LogValue.hi) - (1 : Rat))) = N3.frac (-1387650902964893346975634092186297) (2760913729323987151144678850560000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (251103640887230281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1078481925517182480915890176 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (38038149195000000 : Int) * (412398468299 : Int) * (1078481925517182480915890176 : Int) = (245107413514794372957890625 : Int) * 251103640887230281 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS002G006082Y * q11EdgeS002G006082P00AtanValue.hi) = N3.frac (245107413514794372957890625) (1078481925517182480915890176) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2760913729323987151144678850560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1078481925517182480915890176 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2760913729323987151144678850560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-1387650902964893346975634092186297 : Int) * 1078481925517182480915890176 + (245107413514794372957890625 : Int) * 2760913729323987151144678850560000) * (2760913729323987151144678850560000 : Int) = (-760175924367019752203434092186297 : Int) * 2760913729323987151144678850560000 * 1078481925517182480915890176 := rfl
  have hBridge77 : ((q11EdgeS002G006082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G006082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS002G006082Y * q11EdgeS002G006082P00AtanValue.hi)) = N3.frac (-760175924367019752203434092186297) (2760913729323987151144678850560000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (552182745864797430228935770112000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-302733931570 : Int) * 552182745864797430228935770112000 ≤ (-152035184874633419683300679320347 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34999947563202539050147908681728 rfl
  have hInt80 : (-152035184874633419683300679320347 : Int) * 1099511627776 < ((-302733931570 : Int)+1) * 552182745864797430228935770112000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 517182798301594891178787861430271 rfl
  have hBridge81 : (rdn ((q11EdgeS002G006082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G006082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS002G006082Y * q11EdgeS002G006082P00AtanValue.lo))) = N3.frac (-302733931570) 1099511627776 := root129_rdn_cert (-302733931570 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2760913729323987151144678850560000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-302733931567 : Int)-1) * 2760913729323987151144678850560000 < (-760175924367019752203434092186297 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1412250920402498615879681366294527 rfl
  have hInt84 : (-760175924367019752203434092186297 : Int) * 1099511627776 ≤ (-302733931567 : Int) * 2760913729323987151144678850560000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1348662808921488535264997484265472 rfl
  have hBridge85 : (rup ((q11EdgeS002G006082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G006082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS002G006082Y * q11EdgeS002G006082P00AtanValue.hi))) = N3.frac (-302733931567) 1099511627776 := root129_rup_cert (-302733931567 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G006082P00.g.lo = N3.frac (-151366965785) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-302733931570 : Int) * 549755813888 = (-151366965785 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G006082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G006082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS002G006082Y * q11EdgeS002G006082P00AtanValue.lo))) = q11EdgeS002G006082P00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G006082P00.g.hi = N3.frac (-302733931567) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-302733931567 : Int) * 1099511627776 = (-302733931567 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G006082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G006082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS002G006082Y * q11EdgeS002G006082P00AtanValue.hi))) = q11EdgeS002G006082P00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G006082P00.l.lo = N3.frac (1683798355487) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1683798355487 : Int) * 2199023255552 = (1683798355487 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G006082P00LogValue.lo) = q11EdgeS002G006082P00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G006082P00.l.hi = N3.frac (1683798355489) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1683798355489 : Int) * 2199023255552 = (1683798355489 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G006082P00LogValue.hi) = q11EdgeS002G006082P00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G006082P00.a.lo = N3.frac (824796936597) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (824796936597 : Int) * 549755813888 = (824796936597 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS002G006082P00AtanValue.lo = q11EdgeS002G006082P00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G006082P00.a.hi = N3.frac (412398468299) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (412398468299 : Int) * 274877906944 = (412398468299 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS002G006082P00AtanValue.hi = q11EdgeS002G006082P00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G006082P00_exact : edge (q11EdgeS002G006082X - pinnedEdge 0) q11EdgeS002G006082Y = q11EdgeS002G006082P00 := by
  rw [q11EdgeS002G006082P00U_exact]
  exact q11EdgeS002G006082P00AtU_exact

end Li2Lean.P0.Q11Data
end
