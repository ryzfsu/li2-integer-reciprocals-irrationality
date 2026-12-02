/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S002G032.Coordinates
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
def q11EdgeS002G032082P07U : Rat := ((794911480878003574427 : Rat) / 629676536325279505625)
def q11EdgeS002G032082P07LogArgument : Rat := ((647211902521284552012042783126588528378329 : Rat) / 396492540398601040773291786779644406640625)
def q11EdgeS002G032082P07AtanArgument : Rat := ((794911480878003574427 : Rat) / 123804846793750000000)
theorem q11EdgeS002G032082P07U_exact : q11EdgeS002G032082X - pinnedEdge 7 = q11EdgeS002G032082P07U := by
  have hBridge1 : q11EdgeS002G032082X = N3.frac (12026380673951544146041) (5037412290602236045000) := rfl
  have hBridge2 : pinnedEdge 7 = N3.frac (36) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5037412290602236045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (629676536325279505625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12026380673951544146041 : Int) * 32 - (36 : Int) * 5037412290602236045000) * (629676536325279505625 : Int) = (794911480878003574427 : Int) * 5037412290602236045000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G032082X - pinnedEdge 7) = N3.frac (794911480878003574427) (629676536325279505625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G032082P07U = N3.frac (794911480878003574427) (629676536325279505625) := rfl
  have hInt9 : (629676536325279505625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (629676536325279505625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (794911480878003574427 : Int) * 629676536325279505625 = (794911480878003574427 : Int) * 629676536325279505625 := rfl
  have hBridge12 : (q11EdgeS002G032082X - pinnedEdge 7) = q11EdgeS002G032082P07U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G032082P07LogArgument_exact : q11EdgeS002G032082P07U ^ 2 + q11EdgeS002G032082Y ^ 2 = q11EdgeS002G032082P07LogArgument := by
  have hBridge1 : q11EdgeS002G032082P07U = N3.frac (794911480878003574427) (629676536325279505625) := rfl
  have hInt2 : (629676536325279505625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (629676536325279505625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (396492540398601040773291786779644406640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (794911480878003574427 : Int) * (794911480878003574427 : Int) * (396492540398601040773291786779644406640625 : Int) = (631884262431660642357003720626588528378329 : Int) * 629676536325279505625 * 629676536325279505625 := rfl
  have hBridge6 : (q11EdgeS002G032082P07U * q11EdgeS002G032082P07U) = N3.frac (631884262431660642357003720626588528378329) (396492540398601040773291786779644406640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G032082P07U ^ 2) = (q11EdgeS002G032082P07U * q11EdgeS002G032082P07U) := pow_two q11EdgeS002G032082P07U
  have hBridge8 : (q11EdgeS002G032082P07U ^ 2) = N3.frac (631884262431660642357003720626588528378329) (396492540398601040773291786779644406640625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G032082Y = N3.frac (198087754870000000) (1007482458120447209) := rfl
  have hInt10 : (1007482458120447209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1007482458120447209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1015020903420418664379626974155889681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (198087754870000000 : Int) * (198087754870000000 : Int) * (1015020903420418664379626974155889681 : Int) = (39238758629437208716900000000000000 : Int) * 1007482458120447209 * 1007482458120447209 := rfl
  have hBridge14 : (q11EdgeS002G032082Y * q11EdgeS002G032082Y) = N3.frac (39238758629437208716900000000000000) (1015020903420418664379626974155889681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G032082Y ^ 2) = (q11EdgeS002G032082Y * q11EdgeS002G032082Y) := pow_two q11EdgeS002G032082Y
  have hBridge16 : (q11EdgeS002G032082Y ^ 2) = N3.frac (39238758629437208716900000000000000) (1015020903420418664379626974155889681) := hBridge15.trans hBridge14
  have hInt17 : (396492540398601040773291786779644406640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1015020903420418664379626974155889681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (396492540398601040773291786779644406640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((631884262431660642357003720626588528378329 : Int) * 1015020903420418664379626974155889681 + (39238758629437208716900000000000000 : Int) * 396492540398601040773291786779644406640625) * (396492540398601040773291786779644406640625 : Int) = (647211902521284552012042783126588528378329 : Int) * 396492540398601040773291786779644406640625 * 1015020903420418664379626974155889681 := rfl
  have hBridge21 : ((q11EdgeS002G032082P07U ^ 2) + (q11EdgeS002G032082Y ^ 2)) = N3.frac (647211902521284552012042783126588528378329) (396492540398601040773291786779644406640625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G032082P07LogArgument = N3.frac (647211902521284552012042783126588528378329) (396492540398601040773291786779644406640625) := rfl
  have hInt23 : (396492540398601040773291786779644406640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (396492540398601040773291786779644406640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (647211902521284552012042783126588528378329 : Int) * 396492540398601040773291786779644406640625 = (647211902521284552012042783126588528378329 : Int) * 396492540398601040773291786779644406640625 := rfl
  have hBridge26 : ((q11EdgeS002G032082P07U ^ 2) + (q11EdgeS002G032082Y ^ 2)) = q11EdgeS002G032082P07LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G032082P07AtanArgument_exact : q11EdgeS002G032082P07U / q11EdgeS002G032082Y = q11EdgeS002G032082P07AtanArgument := by
  have hBridge1 : q11EdgeS002G032082P07U = N3.frac (794911480878003574427) (629676536325279505625) := rfl
  have hBridge2 : q11EdgeS002G032082Y = N3.frac (198087754870000000) (1007482458120447209) := rfl
  have hInt3 : (629676536325279505625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1007482458120447209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (123804846793750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (198087754870000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (794911480878003574427 : Int) * 1007482458120447209 * (123804846793750000000 : Int) = (794911480878003574427 : Int) * 629676536325279505625 * (198087754870000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G032082P07U / q11EdgeS002G032082Y) = N3.frac (794911480878003574427) (123804846793750000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G032082P07AtanArgument = N3.frac (794911480878003574427) (123804846793750000000) := rfl
  have hInt10 : (123804846793750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (123804846793750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (794911480878003574427 : Int) * 123804846793750000000 = (794911480878003574427 : Int) * 123804846793750000000 := rfl
  have hBridge13 : (q11EdgeS002G032082P07U / q11EdgeS002G032082Y) = q11EdgeS002G032082P07AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G032082P07LogK : Int := 1
def q11EdgeS002G032082P07LogDown : Rat := ((897390164947 : Rat) / 1099511627776)
def q11EdgeS002G032082P07LogUp : Rat := ((224347541237 : Rat) / 274877906944)
def q11EdgeS002G032082P07LogY : Rat := ((-202121462829 : Rat) / 1996901792723)
theorem q11EdgeS002G032082P07LogK_exact : logRed q11EdgeS002G032082P07LogArgument = q11EdgeS002G032082P07LogK := by
  have hBridge1 : q11EdgeS002G032082P07LogArgument = N3.frac (647211902521284552012042783126588528378329) (396492540398601040773291786779644406640625) := rfl
  have hInt2 : (396492540398601040773291786779644406640625 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-30699639959719335928140894742207856936106 : Int) * 647211902521284552012042783126588528378329 + (50112348557865851813512074456269992213195 : Int) * 396492540398601040773291786779644406640625 = 1 := rfl
  have hBridge4 : q11EdgeS002G032082P07LogArgument.num = (647211902521284552012042783126588528378329 : Int) ∧ q11EdgeS002G032082P07LogArgument.den = (396492540398601040773291786779644406640625 : Nat) := N3.canonical hInt2 (-30699639959719335928140894742207856936106) (50112348557865851813512074456269992213195) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 138 ≤ 647211902521284552012042783126588528378329 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (647211902521284552012042783126588528378329 : Nat) < 2 ^ (138 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 647211902521284552012042783126588528378329 = 138 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 138 ≤ 396492540398601040773291786779644406640625 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (396492540398601040773291786779644406640625 : Nat) < 2 ^ (138 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 396492540398601040773291786779644406640625 = 138 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt13 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (396492540398601040773291786779644406640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (396492540398601040773291786779644406640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (647211902521284552012042783126588528378329 : Int) * 1 * (396492540398601040773291786779644406640625 : Int) = (647211902521284552012042783126588528378329 : Int) * 396492540398601040773291786779644406640625 * (1 : Int) := rfl
  have hBridge22 : (q11EdgeS002G032082P07LogArgument / pow2z (0 : Int)) = N3.frac (647211902521284552012042783126588528378329) (396492540398601040773291786779644406640625) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (396492540398601040773291786779644406640625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 396492540398601040773291786779644406640624 rfl
  have hInt41 : (4 : Int) * 396492540398601040773291786779644406640625 < (647211902521284552012042783126588528378329 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 355665545969449492942961202261187958572486 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS002G032082P07LogArgument / pow2z (0 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (138 : Int) - 138 = 0 := rfl
  have he : (Nat.log2 q11EdgeS002G032082P07LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G032082P07LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 647211902521284552012042783126588528378329 : Int) - (Nat.log2 396492540398601040773291786779644406640625 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS002G032082P07LogArgument (0) he hBridge42
theorem q11EdgeS002G032082P07LogDown_exact : rdn (q11EdgeS002G032082P07LogArgument / pow2z q11EdgeS002G032082P07LogK) = q11EdgeS002G032082P07LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G032082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS002G032082P07LogK]
  have hBridge8 : pow2z q11EdgeS002G032082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G032082P07LogArgument = N3.frac (647211902521284552012042783126588528378329) (396492540398601040773291786779644406640625) := rfl
  have hInt10 : (396492540398601040773291786779644406640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (792985080797202081546583573559288813281250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (647211902521284552012042783126588528378329 : Int) * 1 * (792985080797202081546583573559288813281250 : Int) = (647211902521284552012042783126588528378329 : Int) * 396492540398601040773291786779644406640625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS002G032082P07LogArgument / pow2z q11EdgeS002G032082P07LogK) = N3.frac (647211902521284552012042783126588528378329) (792985080797202081546583573559288813281250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (792985080797202081546583573559288813281250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (897390164947 : Int) * 792985080797202081546583573559288813281250 ≤ (647211902521284552012042783126588528378329 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 68118054063718489777803468552066550522554 rfl
  have hInt18 : (647211902521284552012042783126588528378329 : Int) * 1099511627776 < ((897390164947 : Int)+1) * 792985080797202081546583573559288813281250 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 724867026733483591768780105007222262758695 rfl
  have hBridge19 : (rdn (q11EdgeS002G032082P07LogArgument / pow2z q11EdgeS002G032082P07LogK)) = N3.frac (897390164947) 1099511627776 := root129_rdn_cert (897390164947 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G032082P07LogDown = N3.frac (897390164947) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (897390164947 : Int) * 1099511627776 = (897390164947 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G032082P07LogArgument / pow2z q11EdgeS002G032082P07LogK)) = q11EdgeS002G032082P07LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G032082P07LogUp_exact : rup (q11EdgeS002G032082P07LogArgument / pow2z q11EdgeS002G032082P07LogK) = q11EdgeS002G032082P07LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G032082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS002G032082P07LogK]
  have hBridge8 : pow2z q11EdgeS002G032082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G032082P07LogArgument = N3.frac (647211902521284552012042783126588528378329) (396492540398601040773291786779644406640625) := rfl
  have hInt10 : (396492540398601040773291786779644406640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (792985080797202081546583573559288813281250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (647211902521284552012042783126588528378329 : Int) * 1 * (792985080797202081546583573559288813281250 : Int) = (647211902521284552012042783126588528378329 : Int) * 396492540398601040773291786779644406640625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS002G032082P07LogArgument / pow2z q11EdgeS002G032082P07LogK) = N3.frac (647211902521284552012042783126588528378329) (792985080797202081546583573559288813281250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (792985080797202081546583573559288813281250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((897390164948 : Int)-1) * 792985080797202081546583573559288813281250 < (647211902521284552012042783126588528378329 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 68118054063718489777803468552066550522553 rfl
  have hInt18 : (647211902521284552012042783126588528378329 : Int) * 1099511627776 ≤ (897390164948 : Int) * 792985080797202081546583573559288813281250 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 724867026733483591768780105007222262758696 rfl
  have hBridge19 : (rup (q11EdgeS002G032082P07LogArgument / pow2z q11EdgeS002G032082P07LogK)) = N3.frac (897390164948) 1099511627776 := root129_rup_cert (897390164948 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G032082P07LogUp = N3.frac (224347541237) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (897390164948 : Int) * 274877906944 = (224347541237 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G032082P07LogArgument / pow2z q11EdgeS002G032082P07LogK)) = q11EdgeS002G032082P07LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G032082P07LogY_exact : logCoordinate q11EdgeS002G032082P07LogDown = q11EdgeS002G032082P07LogY := by
  have hBridge1 : q11EdgeS002G032082P07LogDown = N3.frac (897390164947) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((897390164947 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-202121462829 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS002G032082P07LogDown - (1 : Rat)) = N3.frac (-202121462829) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((897390164947 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1996901792723 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS002G032082P07LogDown + (1 : Rat)) = N3.frac (1996901792723) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1996901792723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1996901792723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-202121462829 : Int) * 1099511627776 * (1996901792723 : Int) = (-202121462829 : Int) * 1099511627776 * (1996901792723 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G032082P07LogDown - (1 : Rat)) / (q11EdgeS002G032082P07LogDown + (1 : Rat))) = N3.frac (-202121462829) (1996901792723) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G032082P07LogDown = ((q11EdgeS002G032082P07LogDown - (1 : Rat)) / (q11EdgeS002G032082P07LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G032082P07LogDown = N3.frac (-202121462829) (1996901792723) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G032082P07LogY = N3.frac (-202121462829) (1996901792723) := rfl
  have hInt23 : (1996901792723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1996901792723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-202121462829 : Int) * 1996901792723 = (-202121462829 : Int) * 1996901792723 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G032082P07LogDown = q11EdgeS002G032082P07LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G032082P07LogH0 : Rat := ((35409912442491345363157591908208158441077072782273505474360741540088478679790321034634218836206624153848591246583055994846148 : Rat) / 35288655583126084002783969813856064194417162416849317110694271992202827226804769265261363660059723340674028536163831316262715)
def q11EdgeS002G032082P07LogH1 : Rat := ((8904359892061386244009121902768130213702205832389120724002547550441498206619086681348936477139507939 : Rat) / 26548681295472174345855255412894904095707165106447414731199191432200133297833740707164035127737850505)
def q11EdgeS002G032082P07LogH2 : Rat := ((447126243137595178335674444663452079979106619265582798336545132345859362848 : Rat) / 2219260511413578061810694947977777746269446492848932697043246856972738687115)
def q11EdgeS002G032082P07LogH3 : Rat := ((16028854593882324046052970249837578918235514105685 : Rat) / 111307612518433263542775809641262679967555841044087)
def q11EdgeS002G032082P07LogH4 : Rat := ((4021042021746259751950108 : Rat) / 35888550928022981301792561)
def q11EdgeS002G032082P07LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G032082P07LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G032082P07LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G032082P07LogP1 : Rat := ((40853085736134828683241 : Rat) / 3987616769780331255754729)
def q11EdgeS002G032082P07LogP2 : Rat := ((1668974614163982997208251297474576501914264081 : Rat) / 15901087502633323363253687091608954281079405863441)
def q11EdgeS002G032082P07LogP3 : Rat := ((68182763003873742997785324757923615214493125560865468757916772966521 : Rat) / 63407443183245087480305569942222221321984185509969505629807053056363962489)
def q11EdgeS002G032082P07LogP4 : Rat := ((2785476262723815914963298997008662337013066086441278543427621325506705612937799971806774561 : Rat) / 252844583766401660436716718218046705673401572442356330773325632687620317122226101972990810740360481)
def q11EdgeS002G032082P07LogP5 : Rat := ((113795300577024474559779053090063071221276968922389800941552803991146260666367213248348771349990916233742965832201 : Rat) / 1008247302375030971508113423253030405554776069052837631734122056920080777908707693293181818858849238304972243890395180464649)
def q11EdgeS002G032082P07LogP6 : Rat := ((4648889170842414001496818530507967291118329274863003243339595722005378838482901874242074658968688878876935060522932737640937714586843441 : Rat) / 4020503851036453912453740183052778715601826135733051053499149701969780986784017822919314449413352367012562770764731110249447114376166101461399075121)
theorem q11EdgeS002G032082P07LogH6_exact : hsum (q11EdgeS002G032082P07LogY ^ 2) 6 0 = q11EdgeS002G032082P07LogH6 := by
  have hBridge1 : q11EdgeS002G032082P07LogY = N3.frac (-202121462829) (1996901792723) := rfl
  have hInt2 : (1996901792723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1996901792723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3987616769780331255754729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-202121462829 : Int) * (-202121462829 : Int) * (3987616769780331255754729 : Int) = (40853085736134828683241 : Int) * 1996901792723 * 1996901792723 := rfl
  have hBridge6 : (q11EdgeS002G032082P07LogY * q11EdgeS002G032082P07LogY) = N3.frac (40853085736134828683241) (3987616769780331255754729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G032082P07LogY ^ 2) = (q11EdgeS002G032082P07LogY * q11EdgeS002G032082P07LogY) := pow_two q11EdgeS002G032082P07LogY
  have hBridge8 : (q11EdgeS002G032082P07LogY ^ 2) = N3.frac (40853085736134828683241) (3987616769780331255754729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G032082P07LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G032082P07LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G032082P07LogH5_exact : hsum (q11EdgeS002G032082P07LogY ^ 2) 5 1 = q11EdgeS002G032082P07LogH5 := by
  have hBridge1 : q11EdgeS002G032082P07LogY = N3.frac (-202121462829) (1996901792723) := rfl
  have hInt2 : (1996901792723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1996901792723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3987616769780331255754729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-202121462829 : Int) * (-202121462829 : Int) * (3987616769780331255754729 : Int) = (40853085736134828683241 : Int) * 1996901792723 * 1996901792723 := rfl
  have hBridge6 : (q11EdgeS002G032082P07LogY * q11EdgeS002G032082P07LogY) = N3.frac (40853085736134828683241) (3987616769780331255754729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G032082P07LogY ^ 2) = (q11EdgeS002G032082P07LogY * q11EdgeS002G032082P07LogY) := pow_two q11EdgeS002G032082P07LogY
  have hBridge8 : (q11EdgeS002G032082P07LogY ^ 2) = N3.frac (40853085736134828683241) (3987616769780331255754729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G032082P07LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G032082P07LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3987616769780331255754729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (40853085736134828683241 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3987616769780331255754729 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G032082P07LogY ^ 2) * q11EdgeS002G032082P07LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G032082P07LogY ^ 2) * q11EdgeS002G032082P07LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G032082P07LogY ^ 2) * q11EdgeS002G032082P07LogH6)) = q11EdgeS002G032082P07LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G032082P07LogY ^ 2) 5 0 q11EdgeS002G032082P07LogH6 q11EdgeS002G032082P07LogH5 q11EdgeS002G032082P07LogH6_exact hBridge32
theorem q11EdgeS002G032082P07LogH4_exact : hsum (q11EdgeS002G032082P07LogY ^ 2) 4 2 = q11EdgeS002G032082P07LogH4 := by
  have hBridge1 : q11EdgeS002G032082P07LogY = N3.frac (-202121462829) (1996901792723) := rfl
  have hInt2 : (1996901792723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1996901792723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3987616769780331255754729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-202121462829 : Int) * (-202121462829 : Int) * (3987616769780331255754729 : Int) = (40853085736134828683241 : Int) * 1996901792723 * 1996901792723 := rfl
  have hBridge6 : (q11EdgeS002G032082P07LogY * q11EdgeS002G032082P07LogY) = N3.frac (40853085736134828683241) (3987616769780331255754729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G032082P07LogY ^ 2) = (q11EdgeS002G032082P07LogY * q11EdgeS002G032082P07LogY) := pow_two q11EdgeS002G032082P07LogY
  have hBridge8 : (q11EdgeS002G032082P07LogY ^ 2) = N3.frac (40853085736134828683241) (3987616769780331255754729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G032082P07LogH4 = N3.frac (4021042021746259751950108) (35888550928022981301792561) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G032082P07LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3987616769780331255754729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3987616769780331255754729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (40853085736134828683241 : Int) * (1 : Int) * (3987616769780331255754729 : Int) = (3713916885103166243931 : Int) * 3987616769780331255754729 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G032082P07LogY ^ 2) * q11EdgeS002G032082P07LogH5) = N3.frac (3713916885103166243931) (3987616769780331255754729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3987616769780331255754729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (35888550928022981301792561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3987616769780331255754729 + (3713916885103166243931 : Int) * 9) * (35888550928022981301792561 : Int) = (4021042021746259751950108 : Int) * 9 * 3987616769780331255754729 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G032082P07LogY ^ 2) * q11EdgeS002G032082P07LogH5)) = N3.frac (4021042021746259751950108) (35888550928022981301792561) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (35888550928022981301792561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (35888550928022981301792561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4021042021746259751950108 : Int) * 35888550928022981301792561 = (4021042021746259751950108 : Int) * 35888550928022981301792561 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G032082P07LogY ^ 2) * q11EdgeS002G032082P07LogH5)) = q11EdgeS002G032082P07LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G032082P07LogY ^ 2) 4 1 q11EdgeS002G032082P07LogH5 q11EdgeS002G032082P07LogH4 q11EdgeS002G032082P07LogH5_exact hBridge32
theorem q11EdgeS002G032082P07LogH3_exact : hsum (q11EdgeS002G032082P07LogY ^ 2) 3 3 = q11EdgeS002G032082P07LogH3 := by
  have hBridge1 : q11EdgeS002G032082P07LogY = N3.frac (-202121462829) (1996901792723) := rfl
  have hInt2 : (1996901792723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1996901792723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3987616769780331255754729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-202121462829 : Int) * (-202121462829 : Int) * (3987616769780331255754729 : Int) = (40853085736134828683241 : Int) * 1996901792723 * 1996901792723 := rfl
  have hBridge6 : (q11EdgeS002G032082P07LogY * q11EdgeS002G032082P07LogY) = N3.frac (40853085736134828683241) (3987616769780331255754729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G032082P07LogY ^ 2) = (q11EdgeS002G032082P07LogY * q11EdgeS002G032082P07LogY) := pow_two q11EdgeS002G032082P07LogY
  have hBridge8 : (q11EdgeS002G032082P07LogY ^ 2) = N3.frac (40853085736134828683241) (3987616769780331255754729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G032082P07LogH3 = N3.frac (16028854593882324046052970249837578918235514105685) (111307612518433263542775809641262679967555841044087) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G032082P07LogH4 = N3.frac (4021042021746259751950108) (35888550928022981301792561) := rfl
  have hInt19 : (3987616769780331255754729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (35888550928022981301792561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (15901087502633323363253687091608954281079405863441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (40853085736134828683241 : Int) * (4021042021746259751950108 : Int) * (15901087502633323363253687091608954281079405863441 : Int) = (18252441607000097542754736889803519593729748892 : Int) * 3987616769780331255754729 * 35888550928022981301792561 := rfl
  have hBridge23 : ((q11EdgeS002G032082P07LogY ^ 2) * q11EdgeS002G032082P07LogH4) = N3.frac (18252441607000097542754736889803519593729748892) (15901087502633323363253687091608954281079405863441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (15901087502633323363253687091608954281079405863441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (111307612518433263542775809641262679967555841044087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 15901087502633323363253687091608954281079405863441 + (18252441607000097542754736889803519593729748892 : Int) * 7) * (111307612518433263542775809641262679967555841044087 : Int) = (16028854593882324046052970249837578918235514105685 : Int) * 7 * 15901087502633323363253687091608954281079405863441 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G032082P07LogY ^ 2) * q11EdgeS002G032082P07LogH4)) = N3.frac (16028854593882324046052970249837578918235514105685) (111307612518433263542775809641262679967555841044087) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (111307612518433263542775809641262679967555841044087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (111307612518433263542775809641262679967555841044087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (16028854593882324046052970249837578918235514105685 : Int) * 111307612518433263542775809641262679967555841044087 = (16028854593882324046052970249837578918235514105685 : Int) * 111307612518433263542775809641262679967555841044087 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G032082P07LogY ^ 2) * q11EdgeS002G032082P07LogH4)) = q11EdgeS002G032082P07LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G032082P07LogY ^ 2) 3 2 q11EdgeS002G032082P07LogH4 q11EdgeS002G032082P07LogH3 q11EdgeS002G032082P07LogH4_exact hBridge32
theorem q11EdgeS002G032082P07LogH2_exact : hsum (q11EdgeS002G032082P07LogY ^ 2) 2 4 = q11EdgeS002G032082P07LogH2 := by
  have hBridge1 : q11EdgeS002G032082P07LogY = N3.frac (-202121462829) (1996901792723) := rfl
  have hInt2 : (1996901792723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1996901792723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3987616769780331255754729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-202121462829 : Int) * (-202121462829 : Int) * (3987616769780331255754729 : Int) = (40853085736134828683241 : Int) * 1996901792723 * 1996901792723 := rfl
  have hBridge6 : (q11EdgeS002G032082P07LogY * q11EdgeS002G032082P07LogY) = N3.frac (40853085736134828683241) (3987616769780331255754729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G032082P07LogY ^ 2) = (q11EdgeS002G032082P07LogY * q11EdgeS002G032082P07LogY) := pow_two q11EdgeS002G032082P07LogY
  have hBridge8 : (q11EdgeS002G032082P07LogY ^ 2) = N3.frac (40853085736134828683241) (3987616769780331255754729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G032082P07LogH2 = N3.frac (447126243137595178335674444663452079979106619265582798336545132345859362848) (2219260511413578061810694947977777746269446492848932697043246856972738687115) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G032082P07LogH3 = N3.frac (16028854593882324046052970249837578918235514105685) (111307612518433263542775809641262679967555841044087) := rfl
  have hInt19 : (3987616769780331255754729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (111307612518433263542775809641262679967555841044087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (443852102282715612362138989595555549253889298569786539408649371394547737423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (40853085736134828683241 : Int) * (16028854593882324046052970249837578918235514105685 : Int) * (443852102282715612362138989595555549253889298569786539408649371394547737423 : Int) = (654828170975913194707091013579306145043464139159251785579152190262325085 : Int) * 3987616769780331255754729 * 111307612518433263542775809641262679967555841044087 := rfl
  have hBridge23 : ((q11EdgeS002G032082P07LogY ^ 2) * q11EdgeS002G032082P07LogH3) = N3.frac (654828170975913194707091013579306145043464139159251785579152190262325085) (443852102282715612362138989595555549253889298569786539408649371394547737423) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (443852102282715612362138989595555549253889298569786539408649371394547737423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2219260511413578061810694947977777746269446492848932697043246856972738687115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 443852102282715612362138989595555549253889298569786539408649371394547737423 + (654828170975913194707091013579306145043464139159251785579152190262325085 : Int) * 5) * (2219260511413578061810694947977777746269446492848932697043246856972738687115 : Int) = (447126243137595178335674444663452079979106619265582798336545132345859362848 : Int) * 5 * 443852102282715612362138989595555549253889298569786539408649371394547737423 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G032082P07LogY ^ 2) * q11EdgeS002G032082P07LogH3)) = N3.frac (447126243137595178335674444663452079979106619265582798336545132345859362848) (2219260511413578061810694947977777746269446492848932697043246856972738687115) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2219260511413578061810694947977777746269446492848932697043246856972738687115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2219260511413578061810694947977777746269446492848932697043246856972738687115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (447126243137595178335674444663452079979106619265582798336545132345859362848 : Int) * 2219260511413578061810694947977777746269446492848932697043246856972738687115 = (447126243137595178335674444663452079979106619265582798336545132345859362848 : Int) * 2219260511413578061810694947977777746269446492848932697043246856972738687115 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G032082P07LogY ^ 2) * q11EdgeS002G032082P07LogH3)) = q11EdgeS002G032082P07LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G032082P07LogY ^ 2) 2 3 q11EdgeS002G032082P07LogH3 q11EdgeS002G032082P07LogH2 q11EdgeS002G032082P07LogH3_exact hBridge32
theorem q11EdgeS002G032082P07LogH1_exact : hsum (q11EdgeS002G032082P07LogY ^ 2) 1 5 = q11EdgeS002G032082P07LogH1 := by
  have hBridge1 : q11EdgeS002G032082P07LogY = N3.frac (-202121462829) (1996901792723) := rfl
  have hInt2 : (1996901792723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1996901792723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3987616769780331255754729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-202121462829 : Int) * (-202121462829 : Int) * (3987616769780331255754729 : Int) = (40853085736134828683241 : Int) * 1996901792723 * 1996901792723 := rfl
  have hBridge6 : (q11EdgeS002G032082P07LogY * q11EdgeS002G032082P07LogY) = N3.frac (40853085736134828683241) (3987616769780331255754729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G032082P07LogY ^ 2) = (q11EdgeS002G032082P07LogY * q11EdgeS002G032082P07LogY) := pow_two q11EdgeS002G032082P07LogY
  have hBridge8 : (q11EdgeS002G032082P07LogY ^ 2) = N3.frac (40853085736134828683241) (3987616769780331255754729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G032082P07LogH1 = N3.frac (8904359892061386244009121902768130213702205832389120724002547550441498206619086681348936477139507939) (26548681295472174345855255412894904095707165106447414731199191432200133297833740707164035127737850505) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G032082P07LogH2 = N3.frac (447126243137595178335674444663452079979106619265582798336545132345859362848) (2219260511413578061810694947977777746269446492848932697043246856972738687115) := rfl
  have hInt19 : (3987616769780331255754729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2219260511413578061810694947977777746269446492848932697043246856972738687115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (8849560431824058115285085137631634698569055035482471577066397144066711099277913569054678375912616835 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (40853085736134828683241 : Int) * (447126243137595178335674444663452079979106619265582798336545132345859362848 : Int) * (8849560431824058115285085137631634698569055035482471577066397144066711099277913569054678375912616835 : Int) = (18266486745776042908012255045498505044383598968883048978716802124929035780391037431419367075630368 : Int) * 3987616769780331255754729 * 2219260511413578061810694947977777746269446492848932697043246856972738687115 := rfl
  have hBridge23 : ((q11EdgeS002G032082P07LogY ^ 2) * q11EdgeS002G032082P07LogH2) = N3.frac (18266486745776042908012255045498505044383598968883048978716802124929035780391037431419367075630368) (8849560431824058115285085137631634698569055035482471577066397144066711099277913569054678375912616835) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (8849560431824058115285085137631634698569055035482471577066397144066711099277913569054678375912616835 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (26548681295472174345855255412894904095707165106447414731199191432200133297833740707164035127737850505 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 8849560431824058115285085137631634698569055035482471577066397144066711099277913569054678375912616835 + (18266486745776042908012255045498505044383598968883048978716802124929035780391037431419367075630368 : Int) * 3) * (26548681295472174345855255412894904095707165106447414731199191432200133297833740707164035127737850505 : Int) = (8904359892061386244009121902768130213702205832389120724002547550441498206619086681348936477139507939 : Int) * 3 * 8849560431824058115285085137631634698569055035482471577066397144066711099277913569054678375912616835 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G032082P07LogY ^ 2) * q11EdgeS002G032082P07LogH2)) = N3.frac (8904359892061386244009121902768130213702205832389120724002547550441498206619086681348936477139507939) (26548681295472174345855255412894904095707165106447414731199191432200133297833740707164035127737850505) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (26548681295472174345855255412894904095707165106447414731199191432200133297833740707164035127737850505 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (26548681295472174345855255412894904095707165106447414731199191432200133297833740707164035127737850505 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8904359892061386244009121902768130213702205832389120724002547550441498206619086681348936477139507939 : Int) * 26548681295472174345855255412894904095707165106447414731199191432200133297833740707164035127737850505 = (8904359892061386244009121902768130213702205832389120724002547550441498206619086681348936477139507939 : Int) * 26548681295472174345855255412894904095707165106447414731199191432200133297833740707164035127737850505 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G032082P07LogY ^ 2) * q11EdgeS002G032082P07LogH2)) = q11EdgeS002G032082P07LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G032082P07LogY ^ 2) 1 4 q11EdgeS002G032082P07LogH2 q11EdgeS002G032082P07LogH1 q11EdgeS002G032082P07LogH2_exact hBridge32
theorem q11EdgeS002G032082P07LogH0_exact : hsum (q11EdgeS002G032082P07LogY ^ 2) 0 6 = q11EdgeS002G032082P07LogH0 := by
  have hBridge1 : q11EdgeS002G032082P07LogY = N3.frac (-202121462829) (1996901792723) := rfl
  have hInt2 : (1996901792723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1996901792723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3987616769780331255754729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-202121462829 : Int) * (-202121462829 : Int) * (3987616769780331255754729 : Int) = (40853085736134828683241 : Int) * 1996901792723 * 1996901792723 := rfl
  have hBridge6 : (q11EdgeS002G032082P07LogY * q11EdgeS002G032082P07LogY) = N3.frac (40853085736134828683241) (3987616769780331255754729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G032082P07LogY ^ 2) = (q11EdgeS002G032082P07LogY * q11EdgeS002G032082P07LogY) := pow_two q11EdgeS002G032082P07LogY
  have hBridge8 : (q11EdgeS002G032082P07LogY ^ 2) = N3.frac (40853085736134828683241) (3987616769780331255754729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G032082P07LogH0 = N3.frac (35409912442491345363157591908208158441077072782273505474360741540088478679790321034634218836206624153848591246583055994846148) (35288655583126084002783969813856064194417162416849317110694271992202827226804769265261363660059723340674028536163831316262715) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G032082P07LogH1 = N3.frac (8904359892061386244009121902768130213702205832389120724002547550441498206619086681348936477139507939) (26548681295472174345855255412894904095707165106447414731199191432200133297833740707164035127737850505) := rfl
  have hInt19 : (3987616769780331255754729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (26548681295472174345855255412894904095707165106447414731199191432200133297833740707164035127737850505 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (35288655583126084002783969813856064194417162416849317110694271992202827226804769265261363660059723340674028536163831316262715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (40853085736134828683241 : Int) * (8904359892061386244009121902768130213702205832389120724002547550441498206619086681348936477139507939 : Int) * (35288655583126084002783969813856064194417162416849317110694271992202827226804769265261363660059723340674028536163831316262715 : Int) = (121256859365261360373622094352094246659910365424188363666469547885651452985551769372855176146900813174562710419224678583433 : Int) * 3987616769780331255754729 * 26548681295472174345855255412894904095707165106447414731199191432200133297833740707164035127737850505 := rfl
  have hBridge23 : ((q11EdgeS002G032082P07LogY ^ 2) * q11EdgeS002G032082P07LogH1) = N3.frac (121256859365261360373622094352094246659910365424188363666469547885651452985551769372855176146900813174562710419224678583433) (35288655583126084002783969813856064194417162416849317110694271992202827226804769265261363660059723340674028536163831316262715) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (35288655583126084002783969813856064194417162416849317110694271992202827226804769265261363660059723340674028536163831316262715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (35288655583126084002783969813856064194417162416849317110694271992202827226804769265261363660059723340674028536163831316262715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 35288655583126084002783969813856064194417162416849317110694271992202827226804769265261363660059723340674028536163831316262715 + (121256859365261360373622094352094246659910365424188363666469547885651452985551769372855176146900813174562710419224678583433 : Int) * 1) * (35288655583126084002783969813856064194417162416849317110694271992202827226804769265261363660059723340674028536163831316262715 : Int) = (35409912442491345363157591908208158441077072782273505474360741540088478679790321034634218836206624153848591246583055994846148 : Int) * 1 * 35288655583126084002783969813856064194417162416849317110694271992202827226804769265261363660059723340674028536163831316262715 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G032082P07LogY ^ 2) * q11EdgeS002G032082P07LogH1)) = N3.frac (35409912442491345363157591908208158441077072782273505474360741540088478679790321034634218836206624153848591246583055994846148) (35288655583126084002783969813856064194417162416849317110694271992202827226804769265261363660059723340674028536163831316262715) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (35288655583126084002783969813856064194417162416849317110694271992202827226804769265261363660059723340674028536163831316262715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (35288655583126084002783969813856064194417162416849317110694271992202827226804769265261363660059723340674028536163831316262715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (35409912442491345363157591908208158441077072782273505474360741540088478679790321034634218836206624153848591246583055994846148 : Int) * 35288655583126084002783969813856064194417162416849317110694271992202827226804769265261363660059723340674028536163831316262715 = (35409912442491345363157591908208158441077072782273505474360741540088478679790321034634218836206624153848591246583055994846148 : Int) * 35288655583126084002783969813856064194417162416849317110694271992202827226804769265261363660059723340674028536163831316262715 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G032082P07LogY ^ 2) * q11EdgeS002G032082P07LogH1)) = q11EdgeS002G032082P07LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G032082P07LogY ^ 2) 0 5 q11EdgeS002G032082P07LogH1 q11EdgeS002G032082P07LogH0 q11EdgeS002G032082P07LogH1_exact hBridge32
theorem q11EdgeS002G032082P07LogP0_exact : (q11EdgeS002G032082P07LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G032082P07LogP0 := by
  have hBridge1 : q11EdgeS002G032082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G032082P07LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G032082P07LogP1_exact : (q11EdgeS002G032082P07LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G032082P07LogP1 := by
  have hBridge1 : q11EdgeS002G032082P07LogP1 = N3.frac (40853085736134828683241) (3987616769780331255754729) := rfl
  have hBridge2 : q11EdgeS002G032082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G032082P07LogY = N3.frac (-202121462829) (1996901792723) := rfl
  have hInt4 : (1996901792723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1996901792723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3987616769780331255754729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-202121462829 : Int) * (-202121462829 : Int) * (3987616769780331255754729 : Int) = (40853085736134828683241 : Int) * 1996901792723 * 1996901792723 := rfl
  have hBridge8 : (q11EdgeS002G032082P07LogY * q11EdgeS002G032082P07LogY) = N3.frac (40853085736134828683241) (3987616769780331255754729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G032082P07LogY ^ 2) = (q11EdgeS002G032082P07LogY * q11EdgeS002G032082P07LogY) := pow_two q11EdgeS002G032082P07LogY
  have hBridge10 : (q11EdgeS002G032082P07LogY ^ 2) = N3.frac (40853085736134828683241) (3987616769780331255754729) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3987616769780331255754729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3987616769780331255754729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (40853085736134828683241 : Int) * (3987616769780331255754729 : Int) = (40853085736134828683241 : Int) * 1 * 3987616769780331255754729 := rfl
  have hBridge15 : (q11EdgeS002G032082P07LogP0 * (q11EdgeS002G032082P07LogY ^ 2)) = N3.frac (40853085736134828683241) (3987616769780331255754729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3987616769780331255754729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3987616769780331255754729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (40853085736134828683241 : Int) * 3987616769780331255754729 = (40853085736134828683241 : Int) * 3987616769780331255754729 := rfl
  have hBridge19 : (q11EdgeS002G032082P07LogP0 * (q11EdgeS002G032082P07LogY ^ 2)) = q11EdgeS002G032082P07LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G032082P07LogY ^ 2) 0 q11EdgeS002G032082P07LogP0 q11EdgeS002G032082P07LogP1 q11EdgeS002G032082P07LogP0_exact hBridge19
theorem q11EdgeS002G032082P07LogP2_exact : (q11EdgeS002G032082P07LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G032082P07LogP2 := by
  have hBridge1 : q11EdgeS002G032082P07LogP2 = N3.frac (1668974614163982997208251297474576501914264081) (15901087502633323363253687091608954281079405863441) := rfl
  have hBridge2 : q11EdgeS002G032082P07LogP1 = N3.frac (40853085736134828683241) (3987616769780331255754729) := rfl
  have hBridge3 : q11EdgeS002G032082P07LogY = N3.frac (-202121462829) (1996901792723) := rfl
  have hInt4 : (1996901792723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1996901792723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3987616769780331255754729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-202121462829 : Int) * (-202121462829 : Int) * (3987616769780331255754729 : Int) = (40853085736134828683241 : Int) * 1996901792723 * 1996901792723 := rfl
  have hBridge8 : (q11EdgeS002G032082P07LogY * q11EdgeS002G032082P07LogY) = N3.frac (40853085736134828683241) (3987616769780331255754729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G032082P07LogY ^ 2) = (q11EdgeS002G032082P07LogY * q11EdgeS002G032082P07LogY) := pow_two q11EdgeS002G032082P07LogY
  have hBridge10 : (q11EdgeS002G032082P07LogY ^ 2) = N3.frac (40853085736134828683241) (3987616769780331255754729) := hBridge9.trans hBridge8
  have hInt11 : (3987616769780331255754729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3987616769780331255754729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (15901087502633323363253687091608954281079405863441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (40853085736134828683241 : Int) * (40853085736134828683241 : Int) * (15901087502633323363253687091608954281079405863441 : Int) = (1668974614163982997208251297474576501914264081 : Int) * 3987616769780331255754729 * 3987616769780331255754729 := rfl
  have hBridge15 : (q11EdgeS002G032082P07LogP1 * (q11EdgeS002G032082P07LogY ^ 2)) = N3.frac (1668974614163982997208251297474576501914264081) (15901087502633323363253687091608954281079405863441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (15901087502633323363253687091608954281079405863441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (15901087502633323363253687091608954281079405863441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1668974614163982997208251297474576501914264081 : Int) * 15901087502633323363253687091608954281079405863441 = (1668974614163982997208251297474576501914264081 : Int) * 15901087502633323363253687091608954281079405863441 := rfl
  have hBridge19 : (q11EdgeS002G032082P07LogP1 * (q11EdgeS002G032082P07LogY ^ 2)) = q11EdgeS002G032082P07LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G032082P07LogY ^ 2) 1 q11EdgeS002G032082P07LogP1 q11EdgeS002G032082P07LogP2 q11EdgeS002G032082P07LogP1_exact hBridge19
theorem q11EdgeS002G032082P07LogP3_exact : (q11EdgeS002G032082P07LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G032082P07LogP3 := by
  have hBridge1 : q11EdgeS002G032082P07LogP3 = N3.frac (68182763003873742997785324757923615214493125560865468757916772966521) (63407443183245087480305569942222221321984185509969505629807053056363962489) := rfl
  have hBridge2 : q11EdgeS002G032082P07LogP2 = N3.frac (1668974614163982997208251297474576501914264081) (15901087502633323363253687091608954281079405863441) := rfl
  have hBridge3 : q11EdgeS002G032082P07LogY = N3.frac (-202121462829) (1996901792723) := rfl
  have hInt4 : (1996901792723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1996901792723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3987616769780331255754729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-202121462829 : Int) * (-202121462829 : Int) * (3987616769780331255754729 : Int) = (40853085736134828683241 : Int) * 1996901792723 * 1996901792723 := rfl
  have hBridge8 : (q11EdgeS002G032082P07LogY * q11EdgeS002G032082P07LogY) = N3.frac (40853085736134828683241) (3987616769780331255754729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G032082P07LogY ^ 2) = (q11EdgeS002G032082P07LogY * q11EdgeS002G032082P07LogY) := pow_two q11EdgeS002G032082P07LogY
  have hBridge10 : (q11EdgeS002G032082P07LogY ^ 2) = N3.frac (40853085736134828683241) (3987616769780331255754729) := hBridge9.trans hBridge8
  have hInt11 : (15901087502633323363253687091608954281079405863441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3987616769780331255754729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (63407443183245087480305569942222221321984185509969505629807053056363962489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1668974614163982997208251297474576501914264081 : Int) * (40853085736134828683241 : Int) * (63407443183245087480305569942222221321984185509969505629807053056363962489 : Int) = (68182763003873742997785324757923615214493125560865468757916772966521 : Int) * 15901087502633323363253687091608954281079405863441 * 3987616769780331255754729 := rfl
  have hBridge15 : (q11EdgeS002G032082P07LogP2 * (q11EdgeS002G032082P07LogY ^ 2)) = N3.frac (68182763003873742997785324757923615214493125560865468757916772966521) (63407443183245087480305569942222221321984185509969505629807053056363962489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (63407443183245087480305569942222221321984185509969505629807053056363962489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (63407443183245087480305569942222221321984185509969505629807053056363962489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (68182763003873742997785324757923615214493125560865468757916772966521 : Int) * 63407443183245087480305569942222221321984185509969505629807053056363962489 = (68182763003873742997785324757923615214493125560865468757916772966521 : Int) * 63407443183245087480305569942222221321984185509969505629807053056363962489 := rfl
  have hBridge19 : (q11EdgeS002G032082P07LogP2 * (q11EdgeS002G032082P07LogY ^ 2)) = q11EdgeS002G032082P07LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G032082P07LogY ^ 2) 2 q11EdgeS002G032082P07LogP2 q11EdgeS002G032082P07LogP3 q11EdgeS002G032082P07LogP2_exact hBridge19
theorem q11EdgeS002G032082P07LogP4_exact : (q11EdgeS002G032082P07LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G032082P07LogP4 := by
  have hBridge1 : q11EdgeS002G032082P07LogP4 = N3.frac (2785476262723815914963298997008662337013066086441278543427621325506705612937799971806774561) (252844583766401660436716718218046705673401572442356330773325632687620317122226101972990810740360481) := rfl
  have hBridge2 : q11EdgeS002G032082P07LogP3 = N3.frac (68182763003873742997785324757923615214493125560865468757916772966521) (63407443183245087480305569942222221321984185509969505629807053056363962489) := rfl
  have hBridge3 : q11EdgeS002G032082P07LogY = N3.frac (-202121462829) (1996901792723) := rfl
  have hInt4 : (1996901792723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1996901792723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3987616769780331255754729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-202121462829 : Int) * (-202121462829 : Int) * (3987616769780331255754729 : Int) = (40853085736134828683241 : Int) * 1996901792723 * 1996901792723 := rfl
  have hBridge8 : (q11EdgeS002G032082P07LogY * q11EdgeS002G032082P07LogY) = N3.frac (40853085736134828683241) (3987616769780331255754729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G032082P07LogY ^ 2) = (q11EdgeS002G032082P07LogY * q11EdgeS002G032082P07LogY) := pow_two q11EdgeS002G032082P07LogY
  have hBridge10 : (q11EdgeS002G032082P07LogY ^ 2) = N3.frac (40853085736134828683241) (3987616769780331255754729) := hBridge9.trans hBridge8
  have hInt11 : (63407443183245087480305569942222221321984185509969505629807053056363962489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3987616769780331255754729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (252844583766401660436716718218046705673401572442356330773325632687620317122226101972990810740360481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (68182763003873742997785324757923615214493125560865468757916772966521 : Int) * (40853085736134828683241 : Int) * (252844583766401660436716718218046705673401572442356330773325632687620317122226101972990810740360481 : Int) = (2785476262723815914963298997008662337013066086441278543427621325506705612937799971806774561 : Int) * 63407443183245087480305569942222221321984185509969505629807053056363962489 * 3987616769780331255754729 := rfl
  have hBridge15 : (q11EdgeS002G032082P07LogP3 * (q11EdgeS002G032082P07LogY ^ 2)) = N3.frac (2785476262723815914963298997008662337013066086441278543427621325506705612937799971806774561) (252844583766401660436716718218046705673401572442356330773325632687620317122226101972990810740360481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (252844583766401660436716718218046705673401572442356330773325632687620317122226101972990810740360481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (252844583766401660436716718218046705673401572442356330773325632687620317122226101972990810740360481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2785476262723815914963298997008662337013066086441278543427621325506705612937799971806774561 : Int) * 252844583766401660436716718218046705673401572442356330773325632687620317122226101972990810740360481 = (2785476262723815914963298997008662337013066086441278543427621325506705612937799971806774561 : Int) * 252844583766401660436716718218046705673401572442356330773325632687620317122226101972990810740360481 := rfl
  have hBridge19 : (q11EdgeS002G032082P07LogP3 * (q11EdgeS002G032082P07LogY ^ 2)) = q11EdgeS002G032082P07LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G032082P07LogY ^ 2) 3 q11EdgeS002G032082P07LogP3 q11EdgeS002G032082P07LogP4 q11EdgeS002G032082P07LogP3_exact hBridge19
theorem q11EdgeS002G032082P07LogP5_exact : (q11EdgeS002G032082P07LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G032082P07LogP5 := by
  have hBridge1 : q11EdgeS002G032082P07LogP5 = N3.frac (113795300577024474559779053090063071221276968922389800941552803991146260666367213248348771349990916233742965832201) (1008247302375030971508113423253030405554776069052837631734122056920080777908707693293181818858849238304972243890395180464649) := rfl
  have hBridge2 : q11EdgeS002G032082P07LogP4 = N3.frac (2785476262723815914963298997008662337013066086441278543427621325506705612937799971806774561) (252844583766401660436716718218046705673401572442356330773325632687620317122226101972990810740360481) := rfl
  have hBridge3 : q11EdgeS002G032082P07LogY = N3.frac (-202121462829) (1996901792723) := rfl
  have hInt4 : (1996901792723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1996901792723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3987616769780331255754729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-202121462829 : Int) * (-202121462829 : Int) * (3987616769780331255754729 : Int) = (40853085736134828683241 : Int) * 1996901792723 * 1996901792723 := rfl
  have hBridge8 : (q11EdgeS002G032082P07LogY * q11EdgeS002G032082P07LogY) = N3.frac (40853085736134828683241) (3987616769780331255754729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G032082P07LogY ^ 2) = (q11EdgeS002G032082P07LogY * q11EdgeS002G032082P07LogY) := pow_two q11EdgeS002G032082P07LogY
  have hBridge10 : (q11EdgeS002G032082P07LogY ^ 2) = N3.frac (40853085736134828683241) (3987616769780331255754729) := hBridge9.trans hBridge8
  have hInt11 : (252844583766401660436716718218046705673401572442356330773325632687620317122226101972990810740360481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3987616769780331255754729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1008247302375030971508113423253030405554776069052837631734122056920080777908707693293181818858849238304972243890395180464649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2785476262723815914963298997008662337013066086441278543427621325506705612937799971806774561 : Int) * (40853085736134828683241 : Int) * (1008247302375030971508113423253030405554776069052837631734122056920080777908707693293181818858849238304972243890395180464649 : Int) = (113795300577024474559779053090063071221276968922389800941552803991146260666367213248348771349990916233742965832201 : Int) * 252844583766401660436716718218046705673401572442356330773325632687620317122226101972990810740360481 * 3987616769780331255754729 := rfl
  have hBridge15 : (q11EdgeS002G032082P07LogP4 * (q11EdgeS002G032082P07LogY ^ 2)) = N3.frac (113795300577024474559779053090063071221276968922389800941552803991146260666367213248348771349990916233742965832201) (1008247302375030971508113423253030405554776069052837631734122056920080777908707693293181818858849238304972243890395180464649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1008247302375030971508113423253030405554776069052837631734122056920080777908707693293181818858849238304972243890395180464649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1008247302375030971508113423253030405554776069052837631734122056920080777908707693293181818858849238304972243890395180464649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (113795300577024474559779053090063071221276968922389800941552803991146260666367213248348771349990916233742965832201 : Int) * 1008247302375030971508113423253030405554776069052837631734122056920080777908707693293181818858849238304972243890395180464649 = (113795300577024474559779053090063071221276968922389800941552803991146260666367213248348771349990916233742965832201 : Int) * 1008247302375030971508113423253030405554776069052837631734122056920080777908707693293181818858849238304972243890395180464649 := rfl
  have hBridge19 : (q11EdgeS002G032082P07LogP4 * (q11EdgeS002G032082P07LogY ^ 2)) = q11EdgeS002G032082P07LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G032082P07LogY ^ 2) 4 q11EdgeS002G032082P07LogP4 q11EdgeS002G032082P07LogP5 q11EdgeS002G032082P07LogP4_exact hBridge19
theorem q11EdgeS002G032082P07LogP6_exact : (q11EdgeS002G032082P07LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G032082P07LogP6 := by
  have hBridge1 : q11EdgeS002G032082P07LogP6 = N3.frac (4648889170842414001496818530507967291118329274863003243339595722005378838482901874242074658968688878876935060522932737640937714586843441) (4020503851036453912453740183052778715601826135733051053499149701969780986784017822919314449413352367012562770764731110249447114376166101461399075121) := rfl
  have hBridge2 : q11EdgeS002G032082P07LogP5 = N3.frac (113795300577024474559779053090063071221276968922389800941552803991146260666367213248348771349990916233742965832201) (1008247302375030971508113423253030405554776069052837631734122056920080777908707693293181818858849238304972243890395180464649) := rfl
  have hBridge3 : q11EdgeS002G032082P07LogY = N3.frac (-202121462829) (1996901792723) := rfl
  have hInt4 : (1996901792723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1996901792723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3987616769780331255754729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-202121462829 : Int) * (-202121462829 : Int) * (3987616769780331255754729 : Int) = (40853085736134828683241 : Int) * 1996901792723 * 1996901792723 := rfl
  have hBridge8 : (q11EdgeS002G032082P07LogY * q11EdgeS002G032082P07LogY) = N3.frac (40853085736134828683241) (3987616769780331255754729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G032082P07LogY ^ 2) = (q11EdgeS002G032082P07LogY * q11EdgeS002G032082P07LogY) := pow_two q11EdgeS002G032082P07LogY
  have hBridge10 : (q11EdgeS002G032082P07LogY ^ 2) = N3.frac (40853085736134828683241) (3987616769780331255754729) := hBridge9.trans hBridge8
  have hInt11 : (1008247302375030971508113423253030405554776069052837631734122056920080777908707693293181818858849238304972243890395180464649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3987616769780331255754729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4020503851036453912453740183052778715601826135733051053499149701969780986784017822919314449413352367012562770764731110249447114376166101461399075121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (113795300577024474559779053090063071221276968922389800941552803991146260666367213248348771349990916233742965832201 : Int) * (40853085736134828683241 : Int) * (4020503851036453912453740183052778715601826135733051053499149701969780986784017822919314449413352367012562770764731110249447114376166101461399075121 : Int) = (4648889170842414001496818530507967291118329274863003243339595722005378838482901874242074658968688878876935060522932737640937714586843441 : Int) * 1008247302375030971508113423253030405554776069052837631734122056920080777908707693293181818858849238304972243890395180464649 * 3987616769780331255754729 := rfl
  have hBridge15 : (q11EdgeS002G032082P07LogP5 * (q11EdgeS002G032082P07LogY ^ 2)) = N3.frac (4648889170842414001496818530507967291118329274863003243339595722005378838482901874242074658968688878876935060522932737640937714586843441) (4020503851036453912453740183052778715601826135733051053499149701969780986784017822919314449413352367012562770764731110249447114376166101461399075121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4020503851036453912453740183052778715601826135733051053499149701969780986784017822919314449413352367012562770764731110249447114376166101461399075121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4020503851036453912453740183052778715601826135733051053499149701969780986784017822919314449413352367012562770764731110249447114376166101461399075121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4648889170842414001496818530507967291118329274863003243339595722005378838482901874242074658968688878876935060522932737640937714586843441 : Int) * 4020503851036453912453740183052778715601826135733051053499149701969780986784017822919314449413352367012562770764731110249447114376166101461399075121 = (4648889170842414001496818530507967291118329274863003243339595722005378838482901874242074658968688878876935060522932737640937714586843441 : Int) * 4020503851036453912453740183052778715601826135733051053499149701969780986784017822919314449413352367012562770764731110249447114376166101461399075121 := rfl
  have hBridge19 : (q11EdgeS002G032082P07LogP5 * (q11EdgeS002G032082P07LogY ^ 2)) = q11EdgeS002G032082P07LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G032082P07LogY ^ 2) 5 q11EdgeS002G032082P07LogP5 q11EdgeS002G032082P07LogP6 q11EdgeS002G032082P07LogP5_exact hBridge19
def q11EdgeS002G032082P07LogPositive : QI := ⟨((538778871539 : Rat) / 1099511627776), ((269389435771 : Rat) / 549755813888)⟩
theorem q11EdgeS002G032082P07LogPositive_exact : logPos q11EdgeS002G032082P07LogArgument q11EdgeS002G032082P07LogK = q11EdgeS002G032082P07LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G032082P07LogArgument q11EdgeS002G032082P07LogK q11EdgeS002G032082P07LogDown q11EdgeS002G032082P07LogUp q11EdgeS002G032082P07LogY q11EdgeS002G032082P07LogH0 q11EdgeS002G032082P07LogP6 q11EdgeS002G032082P07LogPositive
    q11EdgeS002G032082P07LogDown_exact q11EdgeS002G032082P07LogUp_exact q11EdgeS002G032082P07LogY_exact q11EdgeS002G032082P07LogH0_exact q11EdgeS002G032082P07LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G032082P07LogDown = N3.frac (897390164947) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G032082P07LogUp = N3.frac (224347541237) (274877906944) := rfl
  have hBridge6 : q11EdgeS002G032082P07LogY = N3.frac (-202121462829) (1996901792723) := rfl
  have hBridge7 : q11EdgeS002G032082P07LogH0 = N3.frac (35409912442491345363157591908208158441077072782273505474360741540088478679790321034634218836206624153848591246583055994846148) (35288655583126084002783969813856064194417162416849317110694271992202827226804769265261363660059723340674028536163831316262715) := rfl
  have hBridge8 : q11EdgeS002G032082P07LogP6 = N3.frac (4648889170842414001496818530507967291118329274863003243339595722005378838482901874242074658968688878876935060522932737640937714586843441) (4020503851036453912453740183052778715601826135733051053499149701969780986784017822919314449413352367012562770764731110249447114376166101461399075121) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (897390164947 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 897390164946 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G032082P07LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1996901792723 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1996901792722 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-202121462829 : Int) * 1 < (0 : Int) * 1996901792723 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 202121462828 rfl
  have hBridge16 : q11EdgeS002G032082P07LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G032082P07LogY) = N3.frac (202121462829) (1996901792723) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-202121462829) (1996901792723))
  have hInt18 : (1996901792723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (35288655583126084002783969813856064194417162416849317110694271992202827226804769265261363660059723340674028536163831316262715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (70467979596728980093702001044175891195316602438325060759703710376397194367035478264926788619920906292239374047032014192677184367943222945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-202121462829 : Int) * (35409912442491345363157591908208158441077072782273505474360741540088478679790321034634218836206624153848591246583055994846148 : Int) * (70467979596728980093702001044175891195316602438325060759703710376397194367035478264926788619920906292239374047032014192677184367943222945 : Int) = (-7157103301523159061973658718944046476342702153086421946847532633731869656848398366515797084113788823275681612940251925523521318555832692 : Int) * 1996901792723 * 35288655583126084002783969813856064194417162416849317110694271992202827226804769265261363660059723340674028536163831316262715 := rfl
  have hBridge22 : (q11EdgeS002G032082P07LogY * q11EdgeS002G032082P07LogH0) = N3.frac (-7157103301523159061973658718944046476342702153086421946847532633731869656848398366515797084113788823275681612940251925523521318555832692) (70467979596728980093702001044175891195316602438325060759703710376397194367035478264926788619920906292239374047032014192677184367943222945) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (70467979596728980093702001044175891195316602438325060759703710376397194367035478264926788619920906292239374047032014192677184367943222945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (70467979596728980093702001044175891195316602438325060759703710376397194367035478264926788619920906292239374047032014192677184367943222945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-7157103301523159061973658718944046476342702153086421946847532633731869656848398366515797084113788823275681612940251925523521318555832692 : Int) * (70467979596728980093702001044175891195316602438325060759703710376397194367035478264926788619920906292239374047032014192677184367943222945 : Int) = (-14314206603046318123947317437888092952685404306172843893695065267463739313696796733031594168227577646551363225880503851047042637111665384 : Int) * 1 * 70467979596728980093702001044175891195316602438325060759703710376397194367035478264926788619920906292239374047032014192677184367943222945 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G032082P07LogY * q11EdgeS002G032082P07LogH0)) = N3.frac (-14314206603046318123947317437888092952685404306172843893695065267463739313696796733031594168227577646551363225880503851047042637111665384) (70467979596728980093702001044175891195316602438325060759703710376397194367035478264926788619920906292239374047032014192677184367943222945) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1996901792723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (4020503851036453912453740183052778715601826135733051053499149701969780986784017822919314449413352367012562770764731110249447114376166101461399075121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8028551347784420159403641067344556000111903980297885178494935822019606816880685160992362581415681037340682044802659647718171102417345313791889723292859048144483 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (202121462829 : Int) * (4648889170842414001496818530507967291118329274863003243339595722005378838482901874242074658968688878876935060522932737640937714586843441 : Int) * (8028551347784420159403641067344556000111903980297885178494935822019606816880685160992362581415681037340682044802659647718171102417345313791889723292859048144483 : Int) = (939640279740565612220168356975824513320121212369805034115970538549197596240485045926673925730582700706790113100932814633160001427568887652523954589 : Int) * 1996901792723 * 4020503851036453912453740183052778715601826135733051053499149701969780986784017822919314449413352367012562770764731110249447114376166101461399075121 := rfl
  have hBridge32 : ((-q11EdgeS002G032082P07LogY) * q11EdgeS002G032082P07LogP6) = N3.frac (939640279740565612220168356975824513320121212369805034115970538549197596240485045926673925730582700706790113100932814633160001427568887652523954589) (8028551347784420159403641067344556000111903980297885178494935822019606816880685160992362581415681037340682044802659647718171102417345313791889723292859048144483) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1996901792723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1996901792723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3987616769780331255754729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-202121462829 : Int) * (-202121462829 : Int) * (3987616769780331255754729 : Int) = (40853085736134828683241 : Int) * 1996901792723 * 1996901792723 := rfl
  have hBridge37 : (q11EdgeS002G032082P07LogY * q11EdgeS002G032082P07LogY) = N3.frac (40853085736134828683241) (3987616769780331255754729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G032082P07LogY ^ 2) = (q11EdgeS002G032082P07LogY * q11EdgeS002G032082P07LogY) := pow_two q11EdgeS002G032082P07LogY
  have hBridge39 : (q11EdgeS002G032082P07LogY ^ 2) = N3.frac (40853085736134828683241) (3987616769780331255754729) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3987616769780331255754729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3987616769780331255754729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3987616769780331255754729 - (40853085736134828683241 : Int) * 1) * (3987616769780331255754729 : Int) = (3946763684044196427071488 : Int) * 1 * 3987616769780331255754729 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G032082P07LogY ^ 2)) = N3.frac (3946763684044196427071488) (3987616769780331255754729) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (8028551347784420159403641067344556000111903980297885178494935822019606816880685160992362581415681037340682044802659647718171102417345313791889723292859048144483 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3987616769780331255754729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (7946298936009638192722968902062577201595780845339057104709037243967605971662122066480564502751567647153294396265650443189881238644990052495170849403684075339776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3946763684044196427071488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (939640279740565612220168356975824513320121212369805034115970538549197596240485045926673925730582700706790113100932814633160001427568887652523954589 : Int) * 3987616769780331255754729 * (7946298936009638192722968902062577201595780845339057104709037243967605971662122066480564502751567647153294396265650443189881238644990052495170849403684075339776 : Int) = (939640279740565612220168356975824513320121212369805034115970538549197596240485045926673925730582700706790113100932814633160001427568887652523954589 : Int) * 8028551347784420159403641067344556000111903980297885178494935822019606816880685160992362581415681037340682044802659647718171102417345313791889723292859048144483 * (3946763684044196427071488 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G032082P07LogY) * q11EdgeS002G032082P07LogP6) / ((1 : Rat) - (q11EdgeS002G032082P07LogY ^ 2))) = N3.frac (939640279740565612220168356975824513320121212369805034115970538549197596240485045926673925730582700706790113100932814633160001427568887652523954589) (7946298936009638192722968902062577201595780845339057104709037243967605971662122066480564502751567647153294396265650443189881238644990052495170849403684075339776) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (7946298936009638192722968902062577201595780845339057104709037243967605971662122066480564502751567647153294396265650443189881238644990052495170849403684075339776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (3973149468004819096361484451031288600797890422669528552354518621983802985831061033240282251375783823576647198132825221594940619322495026247585424701842037669888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (939640279740565612220168356975824513320121212369805034115970538549197596240485045926673925730582700706790113100932814633160001427568887652523954589 : Int) * (3973149468004819096361484451031288600797890422669528552354518621983802985831061033240282251375783823576647198132825221594940619322495026247585424701842037669888 : Int) = (939640279740565612220168356975824513320121212369805034115970538549197596240485045926673925730582700706790113100932814633160001427568887652523954589 : Int) * 1 * 7946298936009638192722968902062577201595780845339057104709037243967605971662122066480564502751567647153294396265650443189881238644990052495170849403684075339776 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G032082P07LogY) * q11EdgeS002G032082P07LogP6) / ((1 : Rat) - (q11EdgeS002G032082P07LogY ^ 2)))) = N3.frac (939640279740565612220168356975824513320121212369805034115970538549197596240485045926673925730582700706790113100932814633160001427568887652523954589) (3973149468004819096361484451031288600797890422669528552354518621983802985831061033240282251375783823576647198132825221594940619322495026247585424701842037669888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS002G032082P07LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS002G032082P07LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS002G032082P07LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G032082P07LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((224347541237 : Int) * 1099511627776 - (897390164947 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS002G032082P07LogUp - q11EdgeS002G032082P07LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (897390164947 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (897390164947 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (897390164947 : Int) = (1 : Int) * 1099511627776 * (897390164947 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G032082P07LogUp - q11EdgeS002G032082P07LogDown) / q11EdgeS002G032082P07LogDown) = N3.frac (1) (897390164947) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (70467979596728980093702001044175891195316602438325060759703710376397194367035478264926788619920906292239374047032014192677184367943222945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (3973149468004819096361484451031288600797890422669528552354518621983802985831061033240282251375783823576647198132825221594940619322495026247585424701842037669888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (139060231380168668372651955786095101027926164793433499332408151769433104504087136163409878798152433825182651934648882755822921676287325918665489864564471318446080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-14314206603046318123947317437888092952685404306172843893695065267463739313696796733031594168227577646551363225880503851047042637111665384 : Int) * 3973149468004819096361484451031288600797890422669528552354518621983802985831061033240282251375783823576647198132825221594940619322495026247585424701842037669888 - (939640279740565612220168356975824513320121212369805034115970538549197596240485045926673925730582700706790113100932814633160001427568887652523954589 : Int) * 70467979596728980093702001044175891195316602438325060759703710376397194367035478264926788619920906292239374047032014192677184367943222945) * (139060231380168668372651955786095101027926164793433499332408151769433104504087136163409878798152433825182651934648882755822921676287325918665489864564471318446080 : Int) = (-28247395393437311874652935682077226231848792835872462352943777223796762512233107210180525707002241611350453734194314514105727303121998871605844336084949189896311 : Int) * 70467979596728980093702001044175891195316602438325060759703710376397194367035478264926788619920906292239374047032014192677184367943222945 * 3973149468004819096361484451031288600797890422669528552354518621983802985831061033240282251375783823576647198132825221594940619322495026247585424701842037669888 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G032082P07LogY * q11EdgeS002G032082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS002G032082P07LogY) * q11EdgeS002G032082P07LogP6) / ((1 : Rat) - (q11EdgeS002G032082P07LogY ^ 2))))) = N3.frac (-28247395393437311874652935682077226231848792835872462352943777223796762512233107210180525707002241611350453734194314514105727303121998871605844336084949189896311) (139060231380168668372651955786095101027926164793433499332408151769433104504087136163409878798152433825182651934648882755822921676287325918665489864564471318446080) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G032082P07LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (139060231380168668372651955786095101027926164793433499332408151769433104504087136163409878798152433825182651934648882755822921676287325918665489864564471318446080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (13261817110077730977311320856675634482185951690047597821465315987532911730202401748982417945685618765371575540032280231077472846630795089594410883385131008000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-28247395393437311874652935682077226231848792835872462352943777223796762512233107210180525707002241611350453734194314514105727303121998871605844336084949189896311 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 139060231380168668372651955786095101027926164793433499332408151769433104504087136163409878798152433825182651934648882755822921676287325918665489864564471318446080) * (13261817110077730977311320856675634482185951690047597821465315987532911730202401748982417945685618765371575540032280231077472846630795089594410883385131008000000000000000000000 : Int) = (6498509589742682725903903442584298849198203501718639500611883970040907817047930282591535450575720020498032291927587488396753478443151044382830843942562821446314015427275867961 : Int) * 139060231380168668372651955786095101027926164793433499332408151769433104504087136163409878798152433825182651934648882755822921676287325918665489864564471318446080 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G032082P07LogY * q11EdgeS002G032082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS002G032082P07LogY) * q11EdgeS002G032082P07LogP6) / ((1 : Rat) - (q11EdgeS002G032082P07LogY ^ 2))))) + ((q11EdgeS002G032082P07LogK : Rat) * L2.lo)) = N3.frac (6498509589742682725903903442584298849198203501718639500611883970040907817047930282591535450575720020498032291927587488396753478443151044382830843942562821446314015427275867961) (13261817110077730977311320856675634482185951690047597821465315987532911730202401748982417945685618765371575540032280231077472846630795089594410883385131008000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (70467979596728980093702001044175891195316602438325060759703710376397194367035478264926788619920906292239374047032014192677184367943222945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3973149468004819096361484451031288600797890422669528552354518621983802985831061033240282251375783823576647198132825221594940619322495026247585424701842037669888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (139060231380168668372651955786095101027926164793433499332408151769433104504087136163409878798152433825182651934648882755822921676287325918665489864564471318446080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-14314206603046318123947317437888092952685404306172843893695065267463739313696796733031594168227577646551363225880503851047042637111665384 : Int) * 3973149468004819096361484451031288600797890422669528552354518621983802985831061033240282251375783823576647198132825221594940619322495026247585424701842037669888 + (939640279740565612220168356975824513320121212369805034115970538549197596240485045926673925730582700706790113100932814633160001427568887652523954589 : Int) * 70467979596728980093702001044175891195316602438325060759703710376397194367035478264926788619920906292239374047032014192677184367943222945) * (139060231380168668372651955786095101027926164793433499332408151769433104504087136163409878798152433825182651934648882755822921676287325918665489864564471318446080 : Int) = (-28247395393371537055071096089221814446860485119940053868077890871408644574534663378443691753787374436549312945144839206188662006097677671505914513949272513075081 : Int) * 70467979596728980093702001044175891195316602438325060759703710376397194367035478264926788619920906292239374047032014192677184367943222945 * 3973149468004819096361484451031288600797890422669528552354518621983802985831061033240282251375783823576647198132825221594940619322495026247585424701842037669888 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G032082P07LogY * q11EdgeS002G032082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS002G032082P07LogY) * q11EdgeS002G032082P07LogP6) / ((1 : Rat) - (q11EdgeS002G032082P07LogY ^ 2))))) = N3.frac (-28247395393371537055071096089221814446860485119940053868077890871408644574534663378443691753787374436549312945144839206188662006097677671505914513949272513075081) (139060231380168668372651955786095101027926164793433499332408151769433104504087136163409878798152433825182651934648882755822921676287325918665489864564471318446080) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (139060231380168668372651955786095101027926164793433499332408151769433104504087136163409878798152433825182651934648882755822921676287325918665489864564471318446080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (897390164947 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (139060231380168668372651955786095101027926164793433499332408151769433104504087136163409878798152433825182651934648882755822921676287325918665489864564471318446080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-28247395393371537055071096089221814446860485119940053868077890871408644574534663378443691753787374436549312945144839206188662006097677671505914513949272513075081 : Int) * 897390164947 + (1 : Int) * 139060231380168668372651955786095101027926164793433499332408151769433104504087136163409878798152433825182651934648882755822921676287325918665489864564471318446080) * (139060231380168668372651955786095101027926164793433499332408151769433104504087136163409878798152433825182651934648882755822921676287325918665489864564471318446080 : Int) = (-28247395393216576329166125215325937270512584548314817820288609595002812714967824696786054480382149793499397928629332656359279008684528820538527084402463268034441 : Int) * 139060231380168668372651955786095101027926164793433499332408151769433104504087136163409878798152433825182651934648882755822921676287325918665489864564471318446080 * 897390164947 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G032082P07LogY * q11EdgeS002G032082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS002G032082P07LogY) * q11EdgeS002G032082P07LogP6) / ((1 : Rat) - (q11EdgeS002G032082P07LogY ^ 2))))) + ((q11EdgeS002G032082P07LogUp - q11EdgeS002G032082P07LogDown) / q11EdgeS002G032082P07LogDown)) = N3.frac (-28247395393216576329166125215325937270512584548314817820288609595002812714967824696786054480382149793499397928629332656359279008684528820538527084402463268034441) (139060231380168668372651955786095101027926164793433499332408151769433104504087136163409878798152433825182651934648882755822921676287325918665489864564471318446080) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G032082P07LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (139060231380168668372651955786095101027926164793433499332408151769433104504087136163409878798152433825182651934648882755822921676287325918665489864564471318446080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (13261817110077730977311320856675634482185951690047597821465315987532911730202401748982417945685618765371575540032280231077472846630795089594410883385131008000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-28247395393216576329166125215325937270512584548314817820288609595002812714967824696786054480382149793499397928629332656359279008684528820538527084402463268034441 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 139060231380168668372651955786095101027926164793433499332408151769433104504087136163409878798152433825182651934648882755822921676287325918665489864564471318446080) * (13261817110077730977311320856675634482185951690047597821465315987532911730202401748982417945685618765371575540032280231077472846630795089594410883385131008000000000000000000000 : Int) = (6498509589763733707962034727119845879619351825096605392801204896095612797573680506243793782935432521453086163498473555937077779816834872147641422609132840956634248759391467719 : Int) * 139060231380168668372651955786095101027926164793433499332408151769433104504087136163409878798152433825182651934648882755822921676287325918665489864564471318446080 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G032082P07LogY * q11EdgeS002G032082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS002G032082P07LogY) * q11EdgeS002G032082P07LogP6) / ((1 : Rat) - (q11EdgeS002G032082P07LogY ^ 2))))) + ((q11EdgeS002G032082P07LogUp - q11EdgeS002G032082P07LogDown) / q11EdgeS002G032082P07LogDown)) + ((q11EdgeS002G032082P07LogK : Rat) * L2.hi)) = N3.frac (6498509589763733707962034727119845879619351825096605392801204896095612797573680506243793782935432521453086163498473555937077779816834872147641422609132840956634248759391467719) (13261817110077730977311320856675634482185951690047597821465315987532911730202401748982417945685618765371575540032280231077472846630795089594410883385131008000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (13261817110077730977311320856675634482185951690047597821465315987532911730202401748982417945685618765371575540032280231077472846630795089594410883385131008000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (538778871539 : Int) * 13261817110077730977311320856675634482185951690047597821465315987532911730202401748982417945685618765371575540032280231077472846630795089594410883385131008000000000000000000000 ≤ (6498509589742682725903903442584298849198203501718639500611883970040907817047930282591535450575720020498032291927587488396753478443151044382830843942562821446314015427275867961 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11640996414300651658939482512576635106949879431106552718682196609786589639715736653559244013163692017227281554826951205165334549981665578406068435658384385686865731202356084736 rfl
  have hInt115 : (6498509589742682725903903442584298849198203501718639500611883970040907817047930282591535450575720020498032291927587488396753478443151044382830843942562821446314015427275867961 : Int) * 1099511627776 < ((538778871539 : Int)+1) * 13261817110077730977311320856675634482185951690047597821465315987532911730202401748982417945685618765371575540032280231077472846630795089594410883385131008000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1620820695777079318371838344098999375236072258941045102783119377746322090486665095423173932521926748144293985205329025912138296649129511188342447726746622313134268797643915263 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G032082P07LogY * q11EdgeS002G032082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS002G032082P07LogY) * q11EdgeS002G032082P07LogP6) / ((1 : Rat) - (q11EdgeS002G032082P07LogY ^ 2))))) + ((q11EdgeS002G032082P07LogK : Rat) * L2.lo))) = N3.frac (538778871539) 1099511627776 := root129_rdn_cert (538778871539 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (13261817110077730977311320856675634482185951690047597821465315987532911730202401748982417945685618765371575540032280231077472846630795089594410883385131008000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((538778871542 : Int)-1) * 13261817110077730977311320856675634482185951690047597821465315987532911730202401748982417945685618765371575540032280231077472846630795089594410883385131008000000000000000000000 < (6498509589763733707962034727119845879619351825096605392801204896095612797573680506243793782935432521453086163498473555937077779816834872147641422609132840956634248759391467719 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8263161743164489020705972352185149995018489063899732846219967396042774870801547946881115210259691431159920766663839865319487171973378441202148375360400551709421238923447762943 rfl
  have hInt119 : (6498509589763733707962034727119845879619351825096605392801204896095612797573680506243793782935432521453086163498473555937077779816834872147641422609132840956634248759391467719 : Int) * 1099511627776 ≤ (538778871542 : Int) * 13261817110077730977311320856675634482185951690047597821465315987532911730202401748982417945685618765371575540032280231077472846630795089594410883385131008000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4998655366913241956605348504490484487167462626147864975245348591490136859400853802101302735425927334211654773368440365757985674657416648392262508024730456290578761076552237056 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G032082P07LogY * q11EdgeS002G032082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS002G032082P07LogY) * q11EdgeS002G032082P07LogP6) / ((1 : Rat) - (q11EdgeS002G032082P07LogY ^ 2))))) + ((q11EdgeS002G032082P07LogUp - q11EdgeS002G032082P07LogDown) / q11EdgeS002G032082P07LogDown)) + ((q11EdgeS002G032082P07LogK : Rat) * L2.hi))) = N3.frac (538778871542) 1099511627776 := root129_rup_cert (538778871542 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G032082P07LogPositive.lo = N3.frac (538778871539) (1099511627776) := rfl
  have hBridge122 : q11EdgeS002G032082P07LogPositive.hi = N3.frac (269389435771) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (538778871539 : Int) * 1099511627776 = (538778871539 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G032082P07LogY * q11EdgeS002G032082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS002G032082P07LogY) * q11EdgeS002G032082P07LogP6) / ((1 : Rat) - (q11EdgeS002G032082P07LogY ^ 2))))) + ((q11EdgeS002G032082P07LogK : Rat) * L2.lo))) = q11EdgeS002G032082P07LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (538778871542 : Int) * 549755813888 = (269389435771 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G032082P07LogY * q11EdgeS002G032082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS002G032082P07LogY) * q11EdgeS002G032082P07LogP6) / ((1 : Rat) - (q11EdgeS002G032082P07LogY ^ 2))))) + ((q11EdgeS002G032082P07LogUp - q11EdgeS002G032082P07LogDown) / q11EdgeS002G032082P07LogDown)) + ((q11EdgeS002G032082P07LogK : Rat) * L2.hi))) = q11EdgeS002G032082P07LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G032082P07LogValue : QI := ⟨((538778871539 : Rat) / 1099511627776), ((269389435771 : Rat) / 549755813888)⟩
theorem q11EdgeS002G032082P07LogValue_exact : logI q11EdgeS002G032082P07LogArgument = q11EdgeS002G032082P07LogValue := by
  refine q11LogI082_exact q11EdgeS002G032082P07LogArgument q11EdgeS002G032082P07LogK q11EdgeS002G032082P07LogPositive q11EdgeS002G032082P07LogValue q11EdgeS002G032082P07LogK_exact q11EdgeS002G032082P07LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G032082P07LogArgument = N3.frac (647211902521284552012042783126588528378329) (396492540398601040773291786779644406640625) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (396492540398601040773291786779644406640625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 396492540398601040773291786779644406640624 rfl
  have hInt7 : (0 : Int) * 396492540398601040773291786779644406640625 < (647211902521284552012042783126588528378329 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 647211902521284552012042783126588528378328 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G032082P07LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G032082P07LogPositive.lo = N3.frac (538778871539) (1099511627776) := rfl
  have hBridge10 : q11EdgeS002G032082P07LogPositive.hi = N3.frac (269389435771) (549755813888) := rfl
  have hBridge11 : q11EdgeS002G032082P07LogValue.lo = N3.frac (538778871539) (1099511627776) := rfl
  have hBridge12 : q11EdgeS002G032082P07LogValue.hi = N3.frac (269389435771) (549755813888) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (538778871539 : Int) * 1099511627776 = (538778871539 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS002G032082P07LogPositive.lo = q11EdgeS002G032082P07LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (269389435771 : Int) * 549755813888 = (269389435771 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS002G032082P07LogPositive.hi = q11EdgeS002G032082P07LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G032082P07AtanMagnitude : Rat := ((794911480878003574427 : Rat) / 123804846793750000000)
def q11EdgeS002G032082P07AtanReduced : Rat := ((123804846793750000000 : Rat) / 794911480878003574427)
def q11EdgeS002G032082P07AtanRatio : Rat := ((-299692093703003574427 : Rat) / 3303450770305764297708)
def q11EdgeS002G032082P07AtanDown : Rat := ((-49874353319 : Rat) / 549755813888)
def q11EdgeS002G032082P07AtanUp : Rat := ((-99748706637 : Rat) / 1099511627776)
def q11EdgeS002G032082P07AtanIndex : Nat := 1
theorem q11EdgeS002G032082P07AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G032082P07AtanArgument = q11EdgeS002G032082P07AtanMagnitude := by
  have hBridge1 : q11EdgeS002G032082P07AtanArgument = N3.frac (794911480878003574427) (123804846793750000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (123804846793750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 123804846793749999999 rfl
  have hInt5 : (0 : Int) * 123804846793750000000 ≤ (794911480878003574427 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 794911480878003574427 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G032082P07AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G032082P07AtanMagnitude = N3.frac (794911480878003574427) (123804846793750000000) := rfl
  have hInt8 : (123804846793750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (123804846793750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (794911480878003574427 : Int) * 123804846793750000000 = (794911480878003574427 : Int) * 123804846793750000000 := rfl
  have hBridge11 : q11EdgeS002G032082P07AtanArgument = q11EdgeS002G032082P07AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G032082P07AtanReduced_exact : q11AtanPArg082 q11EdgeS002G032082P07AtanMagnitude = q11EdgeS002G032082P07AtanReduced := by
  have hBridge1 : q11EdgeS002G032082P07AtanMagnitude = N3.frac (794911480878003574427) (123804846793750000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (123804846793750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 123804846793749999999 rfl
  have hInt5 : (1 : Int) * 123804846793750000000 < (794911480878003574427 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 671106634084253574426 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G032082P07AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (123804846793750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (794911480878003574427 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (794911480878003574427 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 123804846793750000000 * (794911480878003574427 : Int) = (123804846793750000000 : Int) * 1 * (794911480878003574427 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G032082P07AtanMagnitude) = N3.frac (123804846793750000000) (794911480878003574427) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G032082P07AtanReduced = N3.frac (123804846793750000000) (794911480878003574427) := rfl
  have hInt14 : (794911480878003574427 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (794911480878003574427 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (123804846793750000000 : Int) * 794911480878003574427 = (123804846793750000000 : Int) * 794911480878003574427 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G032082P07AtanMagnitude) = q11EdgeS002G032082P07AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G032082P07AtanIndex_exact : atIdx q11EdgeS002G032082P07AtanReduced = q11EdgeS002G032082P07AtanIndex := by
  have hBridge1 : q11EdgeS002G032082P07AtanReduced = N3.frac (123804846793750000000) (794911480878003574427) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (794911480878003574427 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 794911480878003574426 rfl
  have hInt12 : (1 : Int) * 794911480878003574427 ≤ (123804846793750000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 195527293471996425573 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS002G032082P07AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (794911480878003574427 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 794911480878003574426 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (123804846793750000000 : Int) * 8 < (3 : Int) * 794911480878003574427 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1394295668284010723280 rfl
  have hBridge25 : q11EdgeS002G032082P07AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS002G032082P07AtanIndex]
theorem q11EdgeS002G032082P07AtanRatio_exact : (q11EdgeS002G032082P07AtanReduced - (q11EdgeS002G032082P07AtanIndex : Rat) / 4) / (1 + q11EdgeS002G032082P07AtanReduced * ((q11EdgeS002G032082P07AtanIndex : Rat) / 4)) = q11EdgeS002G032082P07AtanRatio := by
  have hBridge1 : q11EdgeS002G032082P07AtanReduced = N3.frac (123804846793750000000) (794911480878003574427) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS002G032082P07AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS002G032082P07AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS002G032082P07AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G032082P07AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (794911480878003574427 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3179645923512014297708 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((123804846793750000000 : Int) * 4 - (1 : Int) * 794911480878003574427) * (3179645923512014297708 : Int) = (-299692093703003574427 : Int) * 794911480878003574427 * 4 := rfl
  have hBridge16 : (q11EdgeS002G032082P07AtanReduced - ((q11EdgeS002G032082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (-299692093703003574427) (3179645923512014297708) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (794911480878003574427 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (794911480878003574427 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (123804846793750000000 : Int) * (1 : Int) * (794911480878003574427 : Int) = (30951211698437500000 : Int) * 794911480878003574427 * 4 := rfl
  have hBridge22 : (q11EdgeS002G032082P07AtanReduced * ((q11EdgeS002G032082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (30951211698437500000) (794911480878003574427) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (794911480878003574427 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (794911480878003574427 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 794911480878003574427 + (30951211698437500000 : Int) * 1) * (794911480878003574427 : Int) = (825862692576441074427 : Int) * 1 * 794911480878003574427 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G032082P07AtanReduced * ((q11EdgeS002G032082P07AtanIndex : Rat) / (4 : Rat)))) = N3.frac (825862692576441074427) (794911480878003574427) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (3179645923512014297708 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (794911480878003574427 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3303450770305764297708 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (825862692576441074427 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-299692093703003574427 : Int) * 794911480878003574427 * (3303450770305764297708 : Int) = (-299692093703003574427 : Int) * 3179645923512014297708 * (825862692576441074427 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G032082P07AtanReduced - ((q11EdgeS002G032082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G032082P07AtanReduced * ((q11EdgeS002G032082P07AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-299692093703003574427) (3303450770305764297708) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G032082P07AtanRatio = N3.frac (-299692093703003574427) (3303450770305764297708) := rfl
  have hInt35 : (3303450770305764297708 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (3303450770305764297708 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-299692093703003574427 : Int) * 3303450770305764297708 = (-299692093703003574427 : Int) * 3303450770305764297708 := rfl
  have hBridge38 : ((q11EdgeS002G032082P07AtanReduced - ((q11EdgeS002G032082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G032082P07AtanReduced * ((q11EdgeS002G032082P07AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G032082P07AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G032082P07AtanDown_exact : rdn q11EdgeS002G032082P07AtanRatio = q11EdgeS002G032082P07AtanDown := by
  have hBridge1 : q11EdgeS002G032082P07AtanRatio = N3.frac (-299692093703003574427) (3303450770305764297708) := rfl
  have hInt2 : 0 < (3303450770305764297708 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-99748706638 : Int) * 3303450770305764297708 ≤ (-299692093703003574427 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1317824873872251301352 rfl
  have hInt4 : (-299692093703003574427 : Int) * 1099511627776 < ((-99748706638 : Int)+1) * 3303450770305764297708 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1985625896433512996355 rfl
  have hBridge5 : (rdn q11EdgeS002G032082P07AtanRatio) = N3.frac (-99748706638) 1099511627776 := root129_rdn_cert (-99748706638 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G032082P07AtanDown = N3.frac (-49874353319) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-99748706638 : Int) * 549755813888 = (-49874353319 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G032082P07AtanRatio) = q11EdgeS002G032082P07AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G032082P07AtanUp_exact : rup q11EdgeS002G032082P07AtanRatio = q11EdgeS002G032082P07AtanUp := by
  have hBridge1 : q11EdgeS002G032082P07AtanRatio = N3.frac (-299692093703003574427) (3303450770305764297708) := rfl
  have hInt2 : 0 < (3303450770305764297708 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-99748706637 : Int)-1) * 3303450770305764297708 < (-299692093703003574427 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1317824873872251301351 rfl
  have hInt4 : (-299692093703003574427 : Int) * 1099511627776 ≤ (-99748706637 : Int) * 3303450770305764297708 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1985625896433512996356 rfl
  have hBridge5 : (rup q11EdgeS002G032082P07AtanRatio) = N3.frac (-99748706637) 1099511627776 := root129_rup_cert (-99748706637 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G032082P07AtanUp = N3.frac (-99748706637) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-99748706637 : Int) * 1099511627776 = (-99748706637 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G032082P07AtanRatio) = q11EdgeS002G032082P07AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G032082P07AtanH0 : Rat := ((1244847868474989438377201493389194894064793506500879091295557262928924369339986929437045258635230684010342640660483249891 : Rat) / (495 * 2 ^ 390))
def q11EdgeS002G032082P07AtanH1 : Rat := ((1369951674939221612448270152070257837774790001277297041475637702481708459924248995374094054016749 : Rat) / (495 * 2 ^ 312))
def q11EdgeS002G032082P07AtanH2 : Rat := ((2717126481434531022356183093107708935638961878289036438162453268509310531 : Rat) / (495 * 2 ^ 234))
def q11EdgeS002G032082P07AtanH3 : Rat := ((8985543668264923436041678608748547396495467015519 : Rat) / (693 * 2 ^ 156))
def q11EdgeS002G032082P07AtanH4 : Rat := ((3302158943869334213600135 : Rat) / (99 * 2 ^ 78))
def q11EdgeS002G032082P07AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G032082P07AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G032082P07AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G032082P07AtanP1 : Rat := ((2487451118988446315761 : Rat) / (1 * 2 ^ 78))
def q11EdgeS002G032082P07AtanP2 : Rat := ((6187413069356873711422387060737494517009121 : Rat) / (1 * 2 ^ 156))
def q11EdgeS002G032082P07AtanP3 : Rat := ((15390887563015492706959688650216627433935302238538881801283056081 : Rat) / (1 * 2 ^ 234))
def q11EdgeS002G032082P07AtanP4 : Rat := ((38284080490848248893202183403471729902582111094537553146391165387367036663979197192641 : Rat) / (1 * 2 ^ 312))
def q11EdgeS002G032082P07AtanP5 : Rat := ((95229778856404223791214561803230843770414554527832223419156369587739119346264216188343762425650510631514801 : Rat) / (1 * 2 ^ 390))
def q11EdgeS002G032082P07AtanP6 : Rat := ((236879419977384971990726391201911635642658583135193870815094096320445007459957152636518933744249560989831689698506684506991078561 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS002G032082P07AtanH6_exact : hsum (-q11EdgeS002G032082P07AtanDown ^ 2) 6 0 = q11EdgeS002G032082P07AtanH6 := by
  have hBridge1 : q11EdgeS002G032082P07AtanDown = N3.frac (-49874353319) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-49874353319 : Int) * (-49874353319 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2487451118988446315761 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G032082P07AtanDown * q11EdgeS002G032082P07AtanDown) = N3.frac (2487451118988446315761) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G032082P07AtanDown ^ 2) = (q11EdgeS002G032082P07AtanDown * q11EdgeS002G032082P07AtanDown) := pow_two q11EdgeS002G032082P07AtanDown
  have hBridge8 : (q11EdgeS002G032082P07AtanDown ^ 2) = N3.frac (2487451118988446315761) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G032082P07AtanDown ^ 2)) = N3.frac (-2487451118988446315761) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2487451118988446315761) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G032082P07AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G032082P07AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G032082P07AtanH5_exact : hsum (-q11EdgeS002G032082P07AtanDown ^ 2) 5 1 = q11EdgeS002G032082P07AtanH5 := by
  have hBridge1 : q11EdgeS002G032082P07AtanDown = N3.frac (-49874353319) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-49874353319 : Int) * (-49874353319 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2487451118988446315761 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G032082P07AtanDown * q11EdgeS002G032082P07AtanDown) = N3.frac (2487451118988446315761) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G032082P07AtanDown ^ 2) = (q11EdgeS002G032082P07AtanDown * q11EdgeS002G032082P07AtanDown) := pow_two q11EdgeS002G032082P07AtanDown
  have hBridge8 : (q11EdgeS002G032082P07AtanDown ^ 2) = N3.frac (2487451118988446315761) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G032082P07AtanDown ^ 2)) = N3.frac (-2487451118988446315761) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2487451118988446315761) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G032082P07AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G032082P07AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-2487451118988446315761 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G032082P07AtanDown ^ 2)) * q11EdgeS002G032082P07AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G032082P07AtanDown ^ 2)) * q11EdgeS002G032082P07AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G032082P07AtanDown ^ 2)) * q11EdgeS002G032082P07AtanH6)) = q11EdgeS002G032082P07AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G032082P07AtanDown ^ 2) 5 0 q11EdgeS002G032082P07AtanH6 q11EdgeS002G032082P07AtanH5 q11EdgeS002G032082P07AtanH6_exact hBridge33
private theorem root158SharedFracBridge_1dea0dd3b119d951 : q11EdgeS002G032082P07AtanH4 = N3.frac (3302158943869334213600135) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS002G032082P07AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G032082P07AtanH4_exact : hsum (-q11EdgeS002G032082P07AtanDown ^ 2) 4 2 = q11EdgeS002G032082P07AtanH4 := by
  have hBridge1 : q11EdgeS002G032082P07AtanDown = N3.frac (-49874353319) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-49874353319 : Int) * (-49874353319 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2487451118988446315761 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G032082P07AtanDown * q11EdgeS002G032082P07AtanDown) = N3.frac (2487451118988446315761) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G032082P07AtanDown ^ 2) = (q11EdgeS002G032082P07AtanDown * q11EdgeS002G032082P07AtanDown) := pow_two q11EdgeS002G032082P07AtanDown
  have hBridge8 : (q11EdgeS002G032082P07AtanDown ^ 2) = N3.frac (2487451118988446315761) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G032082P07AtanDown ^ 2)) = N3.frac (-2487451118988446315761) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2487451118988446315761) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G032082P07AtanH4 = N3.frac (3302158943869334213600135) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_1dea0dd3b119d951
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G032082P07AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-2487451118988446315761 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-2487451118988446315761 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G032082P07AtanDown ^ 2)) * q11EdgeS002G032082P07AtanH5) = N3.frac (-2487451118988446315761) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-2487451118988446315761 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3302158943869334213600135 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G032082P07AtanDown ^ 2)) * q11EdgeS002G032082P07AtanH5)) = N3.frac (3302158943869334213600135) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3302158943869334213600135 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3302158943869334213600135 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G032082P07AtanDown ^ 2)) * q11EdgeS002G032082P07AtanH5)) = q11EdgeS002G032082P07AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G032082P07AtanDown ^ 2) 4 1 q11EdgeS002G032082P07AtanH5 q11EdgeS002G032082P07AtanH4 q11EdgeS002G032082P07AtanH5_exact hBridge33
private theorem root158SharedFracBridge_7c6e39c270b4cedd : q11EdgeS002G032082P07AtanH3 = N3.frac (8985543668264923436041678608748547396495467015519) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS002G032082P07AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G032082P07AtanH3_exact : hsum (-q11EdgeS002G032082P07AtanDown ^ 2) 3 3 = q11EdgeS002G032082P07AtanH3 := by
  have hBridge1 : q11EdgeS002G032082P07AtanDown = N3.frac (-49874353319) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-49874353319 : Int) * (-49874353319 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2487451118988446315761 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G032082P07AtanDown * q11EdgeS002G032082P07AtanDown) = N3.frac (2487451118988446315761) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G032082P07AtanDown ^ 2) = (q11EdgeS002G032082P07AtanDown * q11EdgeS002G032082P07AtanDown) := pow_two q11EdgeS002G032082P07AtanDown
  have hBridge8 : (q11EdgeS002G032082P07AtanDown ^ 2) = N3.frac (2487451118988446315761) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G032082P07AtanDown ^ 2)) = N3.frac (-2487451118988446315761) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2487451118988446315761) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G032082P07AtanH3 = N3.frac (8985543668264923436041678608748547396495467015519) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_7c6e39c270b4cedd
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G032082P07AtanH4 = N3.frac (3302158943869334213600135) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_1dea0dd3b119d951
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-2487451118988446315761 : Int) * (3302158943869334213600135 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-8213958960005481477660184811921969660802227735 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G032082P07AtanDown ^ 2)) * q11EdgeS002G032082P07AtanH4) = N3.frac (-8213958960005481477660184811921969660802227735) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-8213958960005481477660184811921969660802227735 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (8985543668264923436041678608748547396495467015519 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G032082P07AtanDown ^ 2)) * q11EdgeS002G032082P07AtanH4)) = N3.frac (8985543668264923436041678608748547396495467015519) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (8985543668264923436041678608748547396495467015519 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (8985543668264923436041678608748547396495467015519 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G032082P07AtanDown ^ 2)) * q11EdgeS002G032082P07AtanH4)) = q11EdgeS002G032082P07AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G032082P07AtanDown ^ 2) 3 2 q11EdgeS002G032082P07AtanH4 q11EdgeS002G032082P07AtanH3 q11EdgeS002G032082P07AtanH4_exact hBridge33
private theorem root158SharedFracBridge_b552bb761a660901 : q11EdgeS002G032082P07AtanH2 = N3.frac (2717126481434531022356183093107708935638961878289036438162453268509310531) (((495 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS002G032082P07AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G032082P07AtanH2_exact : hsum (-q11EdgeS002G032082P07AtanDown ^ 2) 2 4 = q11EdgeS002G032082P07AtanH2 := by
  have hBridge1 : q11EdgeS002G032082P07AtanDown = N3.frac (-49874353319) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-49874353319 : Int) * (-49874353319 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2487451118988446315761 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G032082P07AtanDown * q11EdgeS002G032082P07AtanDown) = N3.frac (2487451118988446315761) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G032082P07AtanDown ^ 2) = (q11EdgeS002G032082P07AtanDown * q11EdgeS002G032082P07AtanDown) := pow_two q11EdgeS002G032082P07AtanDown
  have hBridge8 : (q11EdgeS002G032082P07AtanDown ^ 2) = N3.frac (2487451118988446315761) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G032082P07AtanDown ^ 2)) = N3.frac (-2487451118988446315761) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2487451118988446315761) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G032082P07AtanH2 = N3.frac (2717126481434531022356183093107708935638961878289036438162453268509310531) (((495 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_b552bb761a660901
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G032082P07AtanH3 = N3.frac (8985543668264923436041678608748547396495467015519) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_7c6e39c270b4cedd
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((99 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-2487451118988446315761 : Int) * (8985543668264923436041678608748547396495467015519 : Int) * (((99 * 2 ^ 234 : Nat) : Int) : Int) = (-3193014378906447493596045670798628706335454938087327536381264823042137 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G032082P07AtanDown ^ 2)) * q11EdgeS002G032082P07AtanH3) = N3.frac (-3193014378906447493596045670798628706335454938087327536381264823042137) (((99 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((495 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 234 : Nat) : Int) + (-3193014378906447493596045670798628706335454938087327536381264823042137 : Int) * 5) * (((495 * 2 ^ 234 : Nat) : Int) : Int) = (2717126481434531022356183093107708935638961878289036438162453268509310531 : Int) * 5 * ((99 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G032082P07AtanDown ^ 2)) * q11EdgeS002G032082P07AtanH3)) = N3.frac (2717126481434531022356183093107708935638961878289036438162453268509310531) (((495 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (2717126481434531022356183093107708935638961878289036438162453268509310531 : Int) * ((495 * 2 ^ 234 : Nat) : Int) = (2717126481434531022356183093107708935638961878289036438162453268509310531 : Int) * ((495 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G032082P07AtanDown ^ 2)) * q11EdgeS002G032082P07AtanH3)) = q11EdgeS002G032082P07AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G032082P07AtanDown ^ 2) 2 3 q11EdgeS002G032082P07AtanH3 q11EdgeS002G032082P07AtanH2 q11EdgeS002G032082P07AtanH3_exact hBridge33
private theorem root158SharedFracBridge_9602122ff8766d30 : q11EdgeS002G032082P07AtanH1 = N3.frac (1369951674939221612448270152070257837774790001277297041475637702481708459924248995374094054016749) (((495 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS002G032082P07AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G032082P07AtanH1_exact : hsum (-q11EdgeS002G032082P07AtanDown ^ 2) 1 5 = q11EdgeS002G032082P07AtanH1 := by
  have hBridge1 : q11EdgeS002G032082P07AtanDown = N3.frac (-49874353319) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-49874353319 : Int) * (-49874353319 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2487451118988446315761 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G032082P07AtanDown * q11EdgeS002G032082P07AtanDown) = N3.frac (2487451118988446315761) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G032082P07AtanDown ^ 2) = (q11EdgeS002G032082P07AtanDown * q11EdgeS002G032082P07AtanDown) := pow_two q11EdgeS002G032082P07AtanDown
  have hBridge8 : (q11EdgeS002G032082P07AtanDown ^ 2) = N3.frac (2487451118988446315761) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G032082P07AtanDown ^ 2)) = N3.frac (-2487451118988446315761) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2487451118988446315761) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G032082P07AtanH1 = N3.frac (1369951674939221612448270152070257837774790001277297041475637702481708459924248995374094054016749) (((495 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_9602122ff8766d30
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G032082P07AtanH2 = N3.frac (2717126481434531022356183093107708935638961878289036438162453268509310531) (((495 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_b552bb761a660901
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-2487451118988446315761 : Int) * (2717126481434531022356183093107708935638961878289036438162453268509310531 : Int) * (((495 * 2 ^ 312 : Nat) : Int) : Int) = (-6758719306677464095396181984336298590234397897889314154291458809956597707804484132893228579091 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((495 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G032082P07AtanDown ^ 2)) * q11EdgeS002G032082P07AtanH2) = N3.frac (-6758719306677464095396181984336298590234397897889314154291458809956597707804484132893228579091) (((495 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 312 : Nat) : Int) + (-6758719306677464095396181984336298590234397897889314154291458809956597707804484132893228579091 : Int) * 3) * (((495 * 2 ^ 312 : Nat) : Int) : Int) = (1369951674939221612448270152070257837774790001277297041475637702481708459924248995374094054016749 : Int) * 3 * ((495 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G032082P07AtanDown ^ 2)) * q11EdgeS002G032082P07AtanH2)) = N3.frac (1369951674939221612448270152070257837774790001277297041475637702481708459924248995374094054016749) (((495 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (1369951674939221612448270152070257837774790001277297041475637702481708459924248995374094054016749 : Int) * ((495 * 2 ^ 312 : Nat) : Int) = (1369951674939221612448270152070257837774790001277297041475637702481708459924248995374094054016749 : Int) * ((495 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G032082P07AtanDown ^ 2)) * q11EdgeS002G032082P07AtanH2)) = q11EdgeS002G032082P07AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G032082P07AtanDown ^ 2) 1 4 q11EdgeS002G032082P07AtanH2 q11EdgeS002G032082P07AtanH1 q11EdgeS002G032082P07AtanH2_exact hBridge33
private theorem root158SharedFracBridge_ca5e0e01fbf9fecf : q11EdgeS002G032082P07AtanH0 = N3.frac (1244847868474989438377201493389194894064793506500879091295557262928924369339986929437045258635230684010342640660483249891) (((495 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS002G032082P07AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G032082P07AtanH0_exact : hsum (-q11EdgeS002G032082P07AtanDown ^ 2) 0 6 = q11EdgeS002G032082P07AtanH0 := by
  have hBridge1 : q11EdgeS002G032082P07AtanDown = N3.frac (-49874353319) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-49874353319 : Int) * (-49874353319 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2487451118988446315761 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G032082P07AtanDown * q11EdgeS002G032082P07AtanDown) = N3.frac (2487451118988446315761) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G032082P07AtanDown ^ 2) = (q11EdgeS002G032082P07AtanDown * q11EdgeS002G032082P07AtanDown) := pow_two q11EdgeS002G032082P07AtanDown
  have hBridge8 : (q11EdgeS002G032082P07AtanDown ^ 2) = N3.frac (2487451118988446315761) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G032082P07AtanDown ^ 2)) = N3.frac (-2487451118988446315761) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2487451118988446315761) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G032082P07AtanH0 = N3.frac (1244847868474989438377201493389194894064793506500879091295557262928924369339986929437045258635230684010342640660483249891) (((495 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_ca5e0e01fbf9fecf
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G032082P07AtanH1 = N3.frac (1369951674939221612448270152070257837774790001277297041475637702481708459924248995374094054016749) (((495 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_9602122ff8766d30
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-2487451118988446315761 : Int) * (1369951674939221612448270152070257837774790001277297041475637702481708459924248995374094054016749 : Int) * (((495 * 2 ^ 390 : Nat) : Int) : Int) = (-3407687826787663067798496983354791280132633587466259145044672117580096381044702732558696319523443490411334072436680989 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((495 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G032082P07AtanDown ^ 2)) * q11EdgeS002G032082P07AtanH1) = N3.frac (-3407687826787663067798496983354791280132633587466259145044672117580096381044702732558696319523443490411334072436680989) (((495 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 390 : Nat) : Int) + (-3407687826787663067798496983354791280132633587466259145044672117580096381044702732558696319523443490411334072436680989 : Int) * 1) * (((495 * 2 ^ 390 : Nat) : Int) : Int) = (1244847868474989438377201493389194894064793506500879091295557262928924369339986929437045258635230684010342640660483249891 : Int) * 1 * ((495 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G032082P07AtanDown ^ 2)) * q11EdgeS002G032082P07AtanH1)) = N3.frac (1244847868474989438377201493389194894064793506500879091295557262928924369339986929437045258635230684010342640660483249891) (((495 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (1244847868474989438377201493389194894064793506500879091295557262928924369339986929437045258635230684010342640660483249891 : Int) * ((495 * 2 ^ 390 : Nat) : Int) = (1244847868474989438377201493389194894064793506500879091295557262928924369339986929437045258635230684010342640660483249891 : Int) * ((495 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G032082P07AtanDown ^ 2)) * q11EdgeS002G032082P07AtanH1)) = q11EdgeS002G032082P07AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G032082P07AtanDown ^ 2) 0 5 q11EdgeS002G032082P07AtanH1 q11EdgeS002G032082P07AtanH0 q11EdgeS002G032082P07AtanH1_exact hBridge33
theorem q11EdgeS002G032082P07AtanP0_exact : (q11EdgeS002G032082P07AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G032082P07AtanP0 := by
  have hBridge1 : q11EdgeS002G032082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G032082P07AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_4c4ad173e129149f : q11EdgeS002G032082P07AtanP1 = N3.frac (2487451118988446315761) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS002G032082P07AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G032082P07AtanP1_exact : (q11EdgeS002G032082P07AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G032082P07AtanP1 := by
  have hBridge1 : q11EdgeS002G032082P07AtanP1 = N3.frac (2487451118988446315761) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_4c4ad173e129149f
  have hBridge2 : q11EdgeS002G032082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G032082P07AtanDown = N3.frac (-49874353319) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-49874353319 : Int) * (-49874353319 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2487451118988446315761 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G032082P07AtanDown * q11EdgeS002G032082P07AtanDown) = N3.frac (2487451118988446315761) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G032082P07AtanDown ^ 2) = (q11EdgeS002G032082P07AtanDown * q11EdgeS002G032082P07AtanDown) := pow_two q11EdgeS002G032082P07AtanDown
  have hBridge10 : (q11EdgeS002G032082P07AtanDown ^ 2) = N3.frac (2487451118988446315761) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (2487451118988446315761 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2487451118988446315761 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G032082P07AtanP0 * (q11EdgeS002G032082P07AtanDown ^ 2)) = N3.frac (2487451118988446315761) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2487451118988446315761 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (2487451118988446315761 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G032082P07AtanP0 * (q11EdgeS002G032082P07AtanDown ^ 2)) = q11EdgeS002G032082P07AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G032082P07AtanDown ^ 2) 0 q11EdgeS002G032082P07AtanP0 q11EdgeS002G032082P07AtanP1 q11EdgeS002G032082P07AtanP0_exact hBridge19
private theorem root158SharedFracBridge_57b7ced654d5b867 : q11EdgeS002G032082P07AtanP2 = N3.frac (6187413069356873711422387060737494517009121) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS002G032082P07AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G032082P07AtanP2_exact : (q11EdgeS002G032082P07AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G032082P07AtanP2 := by
  have hBridge1 : q11EdgeS002G032082P07AtanP2 = N3.frac (6187413069356873711422387060737494517009121) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_57b7ced654d5b867
  have hBridge2 : q11EdgeS002G032082P07AtanP1 = N3.frac (2487451118988446315761) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_4c4ad173e129149f
  have hBridge3 : q11EdgeS002G032082P07AtanDown = N3.frac (-49874353319) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-49874353319 : Int) * (-49874353319 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2487451118988446315761 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G032082P07AtanDown * q11EdgeS002G032082P07AtanDown) = N3.frac (2487451118988446315761) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G032082P07AtanDown ^ 2) = (q11EdgeS002G032082P07AtanDown * q11EdgeS002G032082P07AtanDown) := pow_two q11EdgeS002G032082P07AtanDown
  have hBridge10 : (q11EdgeS002G032082P07AtanDown ^ 2) = N3.frac (2487451118988446315761) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2487451118988446315761 : Int) * (2487451118988446315761 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (6187413069356873711422387060737494517009121 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G032082P07AtanP1 * (q11EdgeS002G032082P07AtanDown ^ 2)) = N3.frac (6187413069356873711422387060737494517009121) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6187413069356873711422387060737494517009121 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (6187413069356873711422387060737494517009121 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G032082P07AtanP1 * (q11EdgeS002G032082P07AtanDown ^ 2)) = q11EdgeS002G032082P07AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G032082P07AtanDown ^ 2) 1 q11EdgeS002G032082P07AtanP1 q11EdgeS002G032082P07AtanP2 q11EdgeS002G032082P07AtanP1_exact hBridge19
private theorem root158SharedFracBridge_e96d8174e380e58f : q11EdgeS002G032082P07AtanP3 = N3.frac (15390887563015492706959688650216627433935302238538881801283056081) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS002G032082P07AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G032082P07AtanP3_exact : (q11EdgeS002G032082P07AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G032082P07AtanP3 := by
  have hBridge1 : q11EdgeS002G032082P07AtanP3 = N3.frac (15390887563015492706959688650216627433935302238538881801283056081) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_e96d8174e380e58f
  have hBridge2 : q11EdgeS002G032082P07AtanP2 = N3.frac (6187413069356873711422387060737494517009121) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_57b7ced654d5b867
  have hBridge3 : q11EdgeS002G032082P07AtanDown = N3.frac (-49874353319) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-49874353319 : Int) * (-49874353319 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2487451118988446315761 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G032082P07AtanDown * q11EdgeS002G032082P07AtanDown) = N3.frac (2487451118988446315761) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G032082P07AtanDown ^ 2) = (q11EdgeS002G032082P07AtanDown * q11EdgeS002G032082P07AtanDown) := pow_two q11EdgeS002G032082P07AtanDown
  have hBridge10 : (q11EdgeS002G032082P07AtanDown ^ 2) = N3.frac (2487451118988446315761) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6187413069356873711422387060737494517009121 : Int) * (2487451118988446315761 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (15390887563015492706959688650216627433935302238538881801283056081 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G032082P07AtanP2 * (q11EdgeS002G032082P07AtanDown ^ 2)) = N3.frac (15390887563015492706959688650216627433935302238538881801283056081) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (15390887563015492706959688650216627433935302238538881801283056081 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (15390887563015492706959688650216627433935302238538881801283056081 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G032082P07AtanP2 * (q11EdgeS002G032082P07AtanDown ^ 2)) = q11EdgeS002G032082P07AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G032082P07AtanDown ^ 2) 2 q11EdgeS002G032082P07AtanP2 q11EdgeS002G032082P07AtanP3 q11EdgeS002G032082P07AtanP2_exact hBridge19
private theorem root158SharedFracBridge_4c01884bdb187b14 : q11EdgeS002G032082P07AtanP4 = N3.frac (38284080490848248893202183403471729902582111094537553146391165387367036663979197192641) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS002G032082P07AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G032082P07AtanP4_exact : (q11EdgeS002G032082P07AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G032082P07AtanP4 := by
  have hBridge1 : q11EdgeS002G032082P07AtanP4 = N3.frac (38284080490848248893202183403471729902582111094537553146391165387367036663979197192641) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_4c01884bdb187b14
  have hBridge2 : q11EdgeS002G032082P07AtanP3 = N3.frac (15390887563015492706959688650216627433935302238538881801283056081) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_e96d8174e380e58f
  have hBridge3 : q11EdgeS002G032082P07AtanDown = N3.frac (-49874353319) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-49874353319 : Int) * (-49874353319 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2487451118988446315761 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G032082P07AtanDown * q11EdgeS002G032082P07AtanDown) = N3.frac (2487451118988446315761) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G032082P07AtanDown ^ 2) = (q11EdgeS002G032082P07AtanDown * q11EdgeS002G032082P07AtanDown) := pow_two q11EdgeS002G032082P07AtanDown
  have hBridge10 : (q11EdgeS002G032082P07AtanDown ^ 2) = N3.frac (2487451118988446315761) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (15390887563015492706959688650216627433935302238538881801283056081 : Int) * (2487451118988446315761 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (38284080490848248893202183403471729902582111094537553146391165387367036663979197192641 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G032082P07AtanP3 * (q11EdgeS002G032082P07AtanDown ^ 2)) = N3.frac (38284080490848248893202183403471729902582111094537553146391165387367036663979197192641) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (38284080490848248893202183403471729902582111094537553146391165387367036663979197192641 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (38284080490848248893202183403471729902582111094537553146391165387367036663979197192641 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G032082P07AtanP3 * (q11EdgeS002G032082P07AtanDown ^ 2)) = q11EdgeS002G032082P07AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G032082P07AtanDown ^ 2) 3 q11EdgeS002G032082P07AtanP3 q11EdgeS002G032082P07AtanP4 q11EdgeS002G032082P07AtanP3_exact hBridge19
private theorem root158SharedFracBridge_5dcbb5911d8e38d1 : q11EdgeS002G032082P07AtanP5 = N3.frac (95229778856404223791214561803230843770414554527832223419156369587739119346264216188343762425650510631514801) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS002G032082P07AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G032082P07AtanP5_exact : (q11EdgeS002G032082P07AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G032082P07AtanP5 := by
  have hBridge1 : q11EdgeS002G032082P07AtanP5 = N3.frac (95229778856404223791214561803230843770414554527832223419156369587739119346264216188343762425650510631514801) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_5dcbb5911d8e38d1
  have hBridge2 : q11EdgeS002G032082P07AtanP4 = N3.frac (38284080490848248893202183403471729902582111094537553146391165387367036663979197192641) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_4c01884bdb187b14
  have hBridge3 : q11EdgeS002G032082P07AtanDown = N3.frac (-49874353319) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-49874353319 : Int) * (-49874353319 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2487451118988446315761 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G032082P07AtanDown * q11EdgeS002G032082P07AtanDown) = N3.frac (2487451118988446315761) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G032082P07AtanDown ^ 2) = (q11EdgeS002G032082P07AtanDown * q11EdgeS002G032082P07AtanDown) := pow_two q11EdgeS002G032082P07AtanDown
  have hBridge10 : (q11EdgeS002G032082P07AtanDown ^ 2) = N3.frac (2487451118988446315761) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (38284080490848248893202183403471729902582111094537553146391165387367036663979197192641 : Int) * (2487451118988446315761 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (95229778856404223791214561803230843770414554527832223419156369587739119346264216188343762425650510631514801 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G032082P07AtanP4 * (q11EdgeS002G032082P07AtanDown ^ 2)) = N3.frac (95229778856404223791214561803230843770414554527832223419156369587739119346264216188343762425650510631514801) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (95229778856404223791214561803230843770414554527832223419156369587739119346264216188343762425650510631514801 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (95229778856404223791214561803230843770414554527832223419156369587739119346264216188343762425650510631514801 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G032082P07AtanP4 * (q11EdgeS002G032082P07AtanDown ^ 2)) = q11EdgeS002G032082P07AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G032082P07AtanDown ^ 2) 4 q11EdgeS002G032082P07AtanP4 q11EdgeS002G032082P07AtanP5 q11EdgeS002G032082P07AtanP4_exact hBridge19
private theorem root158SharedFracBridge_7f60613d6bc20b16 : q11EdgeS002G032082P07AtanP6 = N3.frac (236879419977384971990726391201911635642658583135193870815094096320445007459957152636518933744249560989831689698506684506991078561) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS002G032082P07AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G032082P07AtanP6_exact : (q11EdgeS002G032082P07AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G032082P07AtanP6 := by
  have hBridge1 : q11EdgeS002G032082P07AtanP6 = N3.frac (236879419977384971990726391201911635642658583135193870815094096320445007459957152636518933744249560989831689698506684506991078561) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_7f60613d6bc20b16
  have hBridge2 : q11EdgeS002G032082P07AtanP5 = N3.frac (95229778856404223791214561803230843770414554527832223419156369587739119346264216188343762425650510631514801) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_5dcbb5911d8e38d1
  have hBridge3 : q11EdgeS002G032082P07AtanDown = N3.frac (-49874353319) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-49874353319 : Int) * (-49874353319 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2487451118988446315761 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G032082P07AtanDown * q11EdgeS002G032082P07AtanDown) = N3.frac (2487451118988446315761) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G032082P07AtanDown ^ 2) = (q11EdgeS002G032082P07AtanDown * q11EdgeS002G032082P07AtanDown) := pow_two q11EdgeS002G032082P07AtanDown
  have hBridge10 : (q11EdgeS002G032082P07AtanDown ^ 2) = N3.frac (2487451118988446315761) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (95229778856404223791214561803230843770414554527832223419156369587739119346264216188343762425650510631514801 : Int) * (2487451118988446315761 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (236879419977384971990726391201911635642658583135193870815094096320445007459957152636518933744249560989831689698506684506991078561 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G032082P07AtanP5 * (q11EdgeS002G032082P07AtanDown ^ 2)) = N3.frac (236879419977384971990726391201911635642658583135193870815094096320445007459957152636518933744249560989831689698506684506991078561) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (236879419977384971990726391201911635642658583135193870815094096320445007459957152636518933744249560989831689698506684506991078561 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (236879419977384971990726391201911635642658583135193870815094096320445007459957152636518933744249560989831689698506684506991078561 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G032082P07AtanP5 * (q11EdgeS002G032082P07AtanDown ^ 2)) = q11EdgeS002G032082P07AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G032082P07AtanDown ^ 2) 5 q11EdgeS002G032082P07AtanP5 q11EdgeS002G032082P07AtanP6 q11EdgeS002G032082P07AtanP5_exact hBridge19
def q11EdgeS002G032082P07AtanSeries : QI := ⟨((-243936378349810356022282812886734795682667052110179957095700466566704761307830913638816798541557246771103494668119293751364088443357324698144618774892717193 : Rat) / (6435 * 2 ^ 507)), ((-243936378347346456352803429259645872568312492085123696173157801845786405472426075579251918931035945148102304031474129394285230372333794285508566714677386103 : Rat) / (6435 * 2 ^ 507))⟩
def q11EdgeS002G032082P07AtanShifted : QI := ⟨((39728312941405806896638989546200843900194698472439660017590583647763404322049007413133731184581902907289114532459470769491979889216851983302083721364532352465550384790471 : Rat) / (613689422607421875 * 2 ^ 507)), ((39728312941640782680451687565124861938499932256545168312834635787225671153161681451802528351536563923537216191846979717761150913442841112484307632645999871376943672755257 : Rat) / (613689422607421875 * 2 ^ 507))⟩
def q11EdgeS002G032082P07AtanPositive : QI := ⟨((364173978116891878626275583428621623429270589749801207208366925434046251876007920470083038537761136820859352341876741934202946733385634323604974105262324349875234754493383 : Rat) / (613689422607421875 * 2 ^ 507)), ((364173978117126854411373942370507779708148020537024733114970480232583660425890429711003948801631330110097800866749919415874580880924663556360459310847549956207170588542009 : Rat) / (613689422607421875 * 2 ^ 507))⟩
def q11EdgeS002G032082P07AtanValue : QI := ⟨((389307083541 : Rat) / 274877906944), ((778614167083 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_8ca9913d2072c85f : q11EdgeS002G032082P07AtanSeries.lo = N3.frac (-243936378349810356022282812886734795682667052110179957095700466566704761307830913638816798541557246771103494668119293751364088443357324698144618774892717193) (((6435 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G032082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8985b6ff5349b20c : q11EdgeS002G032082P07AtanSeries.hi = N3.frac (-243936378347346456352803429259645872568312492085123696173157801845786405472426075579251918931035945148102304031474129394285230372333794285508566714677386103) (((6435 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G032082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G032082P07AtanSeries_exact : atser q11EdgeS002G032082P07AtanRatio = q11EdgeS002G032082P07AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G032082P07AtanRatio q11EdgeS002G032082P07AtanDown q11EdgeS002G032082P07AtanUp q11EdgeS002G032082P07AtanH0 q11EdgeS002G032082P07AtanP6 q11EdgeS002G032082P07AtanSeries
    q11EdgeS002G032082P07AtanDown_exact q11EdgeS002G032082P07AtanUp_exact q11EdgeS002G032082P07AtanH0_exact q11EdgeS002G032082P07AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G032082P07AtanDown = N3.frac (-49874353319) (549755813888) := rfl
  have hBridge5 : q11EdgeS002G032082P07AtanUp = N3.frac (-99748706637) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G032082P07AtanH0 = N3.frac (1244847868474989438377201493389194894064793506500879091295557262928924369339986929437045258635230684010342640660483249891) (((495 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_ca5e0e01fbf9fecf
  have hBridge7 : q11EdgeS002G032082P07AtanP6 = N3.frac (236879419977384971990726391201911635642658583135193870815094096320445007459957152636518933744249560989831689698506684506991078561) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_7f60613d6bc20b16
  have hInt8 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-49874353319 : Int) * 1 < (0 : Int) * 549755813888 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 49874353318 rfl
  have hBridge11 : q11EdgeS002G032082P07AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt14 : (((495 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt15 : (-49874353319 : Int) * (1244847868474989438377201493389194894064793506500879091295557262928924369339986929437045258635230684010342640660483249891 : Int) * (((495 * 2 ^ 429 : Nat) : Int) : Int) = (-62085982420725664964417925275747148923538287422001767183374280386313754781091758953585116996567230875401872710552397126345102238229 : Int) * 549755813888 * ((495 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G032082P07AtanDown * q11EdgeS002G032082P07AtanH0) = N3.frac (-62085982420725664964417925275747148923538287422001767183374280386313754781091758953585116996567230875401872710552397126345102238229) (((495 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS002G032082P07AtanDown) = N3.frac (49874353319) (549755813888) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-49874353319) (549755813888))
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (49874353319 : Int) * (236879419977384971990726391201911635642658583135193870815094096320445007459957152636518933744249560989831689698506684506991078561 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (11814207885951885082746406826261953984259147803772593856595245478116892145367493775194957683793854189317505058366094969784936377732200093959 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS002G032082P07AtanDown) * q11EdgeS002G032082P07AtanP6) = N3.frac (11814207885951885082746406826261953984259147803772593856595245478116892145367493775194957683793854189317505058366094969784936377732200093959) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (11814207885951885082746406826261953984259147803772593856595245478116892145367493775194957683793854189317505058366094969784936377732200093959 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (11814207885951885082746406826261953984259147803772593856595245478116892145367493775194957683793854189317505058366094969784936377732200093959 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS002G032082P07AtanDown) * q11EdgeS002G032082P07AtanP6) / (13 : Rat)) = N3.frac (11814207885951885082746406826261953984259147803772593856595245478116892145367493775194957683793854189317505058366094969784936377732200093959) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((495 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt33 : ((-62085982420725664964417925275747148923538287422001767183374280386313754781091758953585116996567230875401872710552397126345102238229 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (11814207885951885082746406826261953984259147803772593856595245478116892145367493775194957683793854189317505058366094969784936377732200093959 : Int) * ((495 * 2 ^ 429 : Nat) : Int)) * (((6435 * 2 ^ 507 : Nat) : Int) : Int) = (-243936378349810356022282812886734795682667052110179957095700466566704761307830913638816798541557246771103494668119293751364088443357324698144618774892717193 : Int) * ((495 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS002G032082P07AtanDown * q11EdgeS002G032082P07AtanH0) - (((-q11EdgeS002G032082P07AtanDown) * q11EdgeS002G032082P07AtanP6) / (13 : Rat))) = N3.frac (-243936378349810356022282812886734795682667052110179957095700466566704761307830913638816798541557246771103494668119293751364088443357324698144618774892717193) (((6435 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((495 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt36 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt38 : ((-62085982420725664964417925275747148923538287422001767183374280386313754781091758953585116996567230875401872710552397126345102238229 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (11814207885951885082746406826261953984259147803772593856595245478116892145367493775194957683793854189317505058366094969784936377732200093959 : Int) * ((495 * 2 ^ 429 : Nat) : Int)) * (((6435 * 2 ^ 507 : Nat) : Int) : Int) = (-243936378349798659956475720520502876739909052775735540539374731698786732014807577915592884722719803762996538752471869421356306009337237611130663896799697783 : Int) * ((495 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS002G032082P07AtanDown * q11EdgeS002G032082P07AtanH0) + (((-q11EdgeS002G032082P07AtanDown) * q11EdgeS002G032082P07AtanP6) / (13 : Rat))) = N3.frac (-243936378349798659956475720520502876739909052775735540539374731698786732014807577915592884722719803762996538752471869421356306009337237611130663896799697783) (((6435 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-99748706637 : Int) * 549755813888 - (-49874353319 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge44 : (q11EdgeS002G032082P07AtanUp - q11EdgeS002G032082P07AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt48 : ((-243936378349798659956475720520502876739909052775735540539374731698786732014807577915592884722719803762996538752471869421356306009337237611130663896799697783 : Int) * 1099511627776 + (1 : Int) * ((6435 * 2 ^ 507 : Nat) : Int)) * (((6435 * 2 ^ 507 : Nat) : Int) : Int) = (-243936378347346456352803429259645872568312492085123696173157801845786405472426075579251918931035945148102304031474129394285230372333794285508566714677386103 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS002G032082P07AtanDown * q11EdgeS002G032082P07AtanH0) + (((-q11EdgeS002G032082P07AtanDown) * q11EdgeS002G032082P07AtanP6) / (13 : Rat))) + (q11EdgeS002G032082P07AtanUp - q11EdgeS002G032082P07AtanDown)) = N3.frac (-243936378347346456352803429259645872568312492085123696173157801845786405472426075579251918931035945148102304031474129394285230372333794285508566714677386103) (((6435 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS002G032082P07AtanSeries.lo = N3.frac (-243936378349810356022282812886734795682667052110179957095700466566704761307830913638816798541557246771103494668119293751364088443357324698144618774892717193) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_8ca9913d2072c85f
  have hBridge53 : q11EdgeS002G032082P07AtanSeries.hi = N3.frac (-243936378347346456352803429259645872568312492085123696173157801845786405472426075579251918931035945148102304031474129394285230372333794285508566714677386103) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_8985b6ff5349b20c
  have hInt54 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt55 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt56 : (-243936378349810356022282812886734795682667052110179957095700466566704761307830913638816798541557246771103494668119293751364088443357324698144618774892717193 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) = (-243936378349810356022282812886734795682667052110179957095700466566704761307830913638816798541557246771103494668119293751364088443357324698144618774892717193 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS002G032082P07AtanDown * q11EdgeS002G032082P07AtanH0) - (((-q11EdgeS002G032082P07AtanDown) * q11EdgeS002G032082P07AtanP6) / (13 : Rat))) = q11EdgeS002G032082P07AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt59 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt60 : (-243936378347346456352803429259645872568312492085123696173157801845786405472426075579251918931035945148102304031474129394285230372333794285508566714677386103 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) = (-243936378347346456352803429259645872568312492085123696173157801845786405472426075579251918931035945148102304031474129394285230372333794285508566714677386103 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS002G032082P07AtanDown * q11EdgeS002G032082P07AtanH0) + (((-q11EdgeS002G032082P07AtanDown) * q11EdgeS002G032082P07AtanP6) / (13 : Rat))) + (q11EdgeS002G032082P07AtanUp - q11EdgeS002G032082P07AtanDown)) = q11EdgeS002G032082P07AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_ae086dc91f640476 : q11EdgeS002G032082P07AtanShifted.lo = N3.frac (39728312941405806896638989546200843900194698472439660017590583647763404322049007413133731184581902907289114532459470769491979889216851983302083721364532352465550384790471) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G032082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b25f5e25350d11e6 : q11EdgeS002G032082P07AtanShifted.hi = N3.frac (39728312941640782680451687565124861938499932256545168312834635787225671153161681451802528351536563923537216191846979717761150913442841112484307632645999871376943672755257) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G032082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G032082P07AtanShifted_exact : atanS q11EdgeS002G032082P07AtanReduced = q11EdgeS002G032082P07AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G032082P07AtanReduced q11EdgeS002G032082P07AtanRatio q11EdgeS002G032082P07AtanIndex q11EdgeS002G032082P07AtanSeries q11EdgeS002G032082P07AtanShifted
    q11EdgeS002G032082P07AtanIndex_exact q11EdgeS002G032082P07AtanRatio_exact q11EdgeS002G032082P07AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS002G032082P07AtanSeries.lo = N3.frac (-243936378349810356022282812886734795682667052110179957095700466566704761307830913638816798541557246771103494668119293751364088443357324698144618774892717193) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_8ca9913d2072c85f
  have hBridge9 : q11EdgeS002G032082P07AtanSeries.hi = N3.frac (-243936378347346456352803429259645872568312492085123696173157801845786405472426075579251918931035945148102304031474129394285230372333794285508566714677386103) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_8985b6ff5349b20c
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt12 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt13 : ((244978663126864154172 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) + (-243936378349810356022282812886734795682667052110179957095700466566704761307830913638816798541557246771103494668119293751364088443357324698144618774892717193 : Int) * 1000000000000000000000) * (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) = (39728312941405806896638989546200843900194698472439660017590583647763404322049007413133731184581902907289114532459470769491979889216851983302083721364532352465550384790471 : Int) * 1000000000000000000000 * ((6435 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS002G032082P07AtanSeries.lo) = N3.frac (39728312941405806896638989546200843900194698472439660017590583647763404322049007413133731184581902907289114532459470769491979889216851983302083721364532352465550384790471) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt17 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt18 : ((244978663126864154174 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) + (-243936378347346456352803429259645872568312492085123696173157801845786405472426075579251918931035945148102304031474129394285230372333794285508566714677386103 : Int) * 1000000000000000000000) * (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) = (39728312941640782680451687565124861938499932256545168312834635787225671153161681451802528351536563923537216191846979717761150913442841112484307632645999871376943672755257 : Int) * 1000000000000000000000 * ((6435 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS002G032082P07AtanSeries.hi) = N3.frac (39728312941640782680451687565124861938499932256545168312834635787225671153161681451802528351536563923537216191846979717761150913442841112484307632645999871376943672755257) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS002G032082P07AtanShifted.lo = N3.frac (39728312941405806896638989546200843900194698472439660017590583647763404322049007413133731184581902907289114532459470769491979889216851983302083721364532352465550384790471) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ae086dc91f640476
  have hBridge21 : q11EdgeS002G032082P07AtanShifted.hi = N3.frac (39728312941640782680451687565124861938499932256545168312834635787225671153161681451802528351536563923537216191846979717761150913442841112484307632645999871376943672755257) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b25f5e25350d11e6
  have hInt22 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt23 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt24 : (39728312941405806896638989546200843900194698472439660017590583647763404322049007413133731184581902907289114532459470769491979889216851983302083721364532352465550384790471 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) = (39728312941405806896638989546200843900194698472439660017590583647763404322049007413133731184581902907289114532459470769491979889216851983302083721364532352465550384790471 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS002G032082P07AtanSeries.lo) = q11EdgeS002G032082P07AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt27 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt28 : (39728312941640782680451687565124861938499932256545168312834635787225671153161681451802528351536563923537216191846979717761150913442841112484307632645999871376943672755257 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) = (39728312941640782680451687565124861938499932256545168312834635787225671153161681451802528351536563923537216191846979717761150913442841112484307632645999871376943672755257 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS002G032082P07AtanSeries.hi) = q11EdgeS002G032082P07AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS002G032082P07AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_b1435e1608943d50 : q11EdgeS002G032082P07AtanPositive.lo = N3.frac (364173978116891878626275583428621623429270589749801207208366925434046251876007920470083038537761136820859352341876741934202946733385634323604974105262324349875234754493383) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G032082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f951f5e73e0e633b : q11EdgeS002G032082P07AtanPositive.hi = N3.frac (364173978117126854411373942370507779708148020537024733114970480232583660425890429711003948801631330110097800866749919415874580880924663556360459310847549956207170588542009) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G032082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G032082P07AtanPositive_exact : atanP q11EdgeS002G032082P07AtanMagnitude = q11EdgeS002G032082P07AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G032082P07AtanMagnitude q11EdgeS002G032082P07AtanReduced q11EdgeS002G032082P07AtanShifted q11EdgeS002G032082P07AtanPositive
    q11EdgeS002G032082P07AtanReduced_exact q11EdgeS002G032082P07AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G032082P07AtanMagnitude = N3.frac (794911480878003574427) (123804846793750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (123804846793750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 123804846793749999999 rfl
  have hInt7 : (1 : Int) * 123804846793750000000 < (794911480878003574427 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 671106634084253574426 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G032082P07AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G032082P07AtanShifted.lo = N3.frac (39728312941405806896638989546200843900194698472439660017590583647763404322049007413133731184581902907289114532459470769491979889216851983302083721364532352465550384790471) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ae086dc91f640476
  have hBridge24 : q11EdgeS002G032082P07AtanShifted.hi = N3.frac (39728312941640782680451687565124861938499932256545168312834635787225671153161681451802528351536563923537216191846979717761150913442841112484307632645999871376943672755257) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b25f5e25350d11e6
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt32 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt33 : ((157079632679489661923 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) - (39728312941640782680451687565124861938499932256545168312834635787225671153161681451802528351536563923537216191846979717761150913442841112484307632645999871376943672755257 : Int) * 100000000000000000000) * (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) = (364173978116891878626275583428621623429270589749801207208366925434046251876007920470083038537761136820859352341876741934202946733385634323604974105262324349875234754493383 : Int) * 100000000000000000000 * ((613689422607421875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G032082P07AtanShifted.hi) = N3.frac (364173978116891878626275583428621623429270589749801207208366925434046251876007920470083038537761136820859352341876741934202946733385634323604974105262324349875234754493383) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt42 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt43 : ((314159265358979323847 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) - (39728312941405806896638989546200843900194698472439660017590583647763404322049007413133731184581902907289114532459470769491979889216851983302083721364532352465550384790471 : Int) * 200000000000000000000) * (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) = (364173978117126854411373942370507779708148020537024733114970480232583660425890429711003948801631330110097800866749919415874580880924663556360459310847549956207170588542009 : Int) * 200000000000000000000 * ((613689422607421875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G032082P07AtanShifted.lo) = N3.frac (364173978117126854411373942370507779708148020537024733114970480232583660425890429711003948801631330110097800866749919415874580880924663556360459310847549956207170588542009) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G032082P07AtanPositive.lo = N3.frac (364173978116891878626275583428621623429270589749801207208366925434046251876007920470083038537761136820859352341876741934202946733385634323604974105262324349875234754493383) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b1435e1608943d50
  have hBridge46 : q11EdgeS002G032082P07AtanPositive.hi = N3.frac (364173978117126854411373942370507779708148020537024733114970480232583660425890429711003948801631330110097800866749919415874580880924663556360459310847549956207170588542009) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f951f5e73e0e633b
  have hInt47 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt48 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt49 : (364173978116891878626275583428621623429270589749801207208366925434046251876007920470083038537761136820859352341876741934202946733385634323604974105262324349875234754493383 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) = (364173978116891878626275583428621623429270589749801207208366925434046251876007920470083038537761136820859352341876741934202946733385634323604974105262324349875234754493383 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G032082P07AtanShifted.hi) = q11EdgeS002G032082P07AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt52 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt53 : (364173978117126854411373942370507779708148020537024733114970480232583660425890429711003948801631330110097800866749919415874580880924663556360459310847549956207170588542009 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) = (364173978117126854411373942370507779708148020537024733114970480232583660425890429711003948801631330110097800866749919415874580880924663556360459310847549956207170588542009 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G032082P07AtanShifted.lo) = q11EdgeS002G032082P07AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G032082P07AtanValue_exact : atanI q11EdgeS002G032082P07AtanArgument = q11EdgeS002G032082P07AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G032082P07AtanArgument q11EdgeS002G032082P07AtanMagnitude q11EdgeS002G032082P07AtanPositive q11EdgeS002G032082P07AtanValue
    q11EdgeS002G032082P07AtanMagnitude_exact q11EdgeS002G032082P07AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G032082P07AtanArgument = N3.frac (794911480878003574427) (123804846793750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (123804846793750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 123804846793749999999 rfl
  have hInt7 : (0 : Int) * 123804846793750000000 ≤ (794911480878003574427 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 794911480878003574427 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G032082P07AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G032082P07AtanPositive.lo = N3.frac (364173978116891878626275583428621623429270589749801207208366925434046251876007920470083038537761136820859352341876741934202946733385634323604974105262324349875234754493383) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b1435e1608943d50
  have hBridge10 : q11EdgeS002G032082P07AtanPositive.hi = N3.frac (364173978117126854411373942370507779708148020537024733114970480232583660425890429711003948801631330110097800866749919415874580880924663556360459310847549956207170588542009) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f951f5e73e0e633b
  have hInt11 : 0 < ((613689422607421875 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt12 : (1557228334164 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) ≤ (364173978116891878626275583428621623429270589749801207208366925434046251876007920470083038537761136820859352341876741934202946733385634323604974105262324349875234754493383 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 148938908226046032147116518434467515545154785647334323495789918520880739502084773984566971337188106328823537647818799692710942934371268642234397354648307423147272551006208 rfl
  have hInt13 : (364173978116891878626275583428621623429270589749801207208366925434046251876007920470083038537761136820859352341876741934202946733385634323604974105262324349875234754493383 : Int) * 1099511627776 < ((1557228334164 : Int)+1) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 108193276366381615967322882189136006726745746167694020258177121929541879881021680613502401759945600351669087014789221021941315926380348841874111862119692576852727448993791 rfl
  have hBridge14 : (rdn q11EdgeS002G032082P07AtanPositive.lo) = N3.frac (1557228334164) 1099511627776 := root129_rdn_cert (1557228334164 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((613689422607421875 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt16 : ((1557228334166 : Int)-1) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) < (364173978117126854411373942370507779708148020537024733114970480232583660425890429711003948801631330110097800866749919415874580880924663556360459310847549956207170588542009 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 150165331595058588492249795679310924122170326964086663789704696780515549155290512890039503258372520636424309819337646064642860271451567343823301252103648891136250147241983 rfl
  have hInt17 : (364173978117126854411373942370507779708148020537024733114970480232583660425890429711003948801631330110097800866749919415874580880924663556360459310847549956207170588542009 : Int) * 1099511627776 ≤ (1557228334166 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 106966852997369059622189604944292598149730204850941679964262343669907070227815941708029869838761186044068314843270374650009398589300050140285207964664351108863749852758016 rfl
  have hBridge18 : (rup q11EdgeS002G032082P07AtanPositive.hi) = N3.frac (1557228334166) 1099511627776 := root129_rup_cert (1557228334166 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G032082P07AtanValue.lo = N3.frac (389307083541) (274877906944) := rfl
  have hBridge20 : q11EdgeS002G032082P07AtanValue.hi = N3.frac (778614167083) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1557228334164 : Int) * 274877906944 = (389307083541 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G032082P07AtanPositive.lo) = q11EdgeS002G032082P07AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1557228334166 : Int) * 549755813888 = (778614167083 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G032082P07AtanPositive.hi) = q11EdgeS002G032082P07AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G032082P07 : EV := ⟨⟨((-370889828887 : Rat) / 549755813888), ((-741779657771 : Rat) / 1099511627776)⟩, ⟨((538778871539 : Rat) / 2199023255552), ((269389435771 : Rat) / 1099511627776)⟩, ⟨((389307083541 : Rat) / 274877906944), ((778614167083 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS002G032082P07AtU_exact : edge q11EdgeS002G032082P07U q11EdgeS002G032082Y = q11EdgeS002G032082P07 := by
  refine q11Edge082_exact q11EdgeS002G032082P07U q11EdgeS002G032082Y q11EdgeS002G032082P07LogArgument q11EdgeS002G032082P07AtanArgument q11EdgeS002G032082P07LogValue q11EdgeS002G032082P07AtanValue q11EdgeS002G032082P07
    q11EdgeS002G032082P07LogArgument_exact q11EdgeS002G032082P07AtanArgument_exact q11EdgeS002G032082P07LogValue_exact q11EdgeS002G032082P07AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G032082P07U = N3.frac (794911480878003574427) (629676536325279505625) := rfl
  have hBridge5 : q11EdgeS002G032082Y = N3.frac (198087754870000000) (1007482458120447209) := rfl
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
  have hInt17 : 0 < (629676536325279505625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 629676536325279505624 rfl
  have hInt18 : (0 : Int) * 629676536325279505625 ≤ (794911480878003574427 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 794911480878003574427 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G032082P07U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1007482458120447209 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1007482458120447208 rfl
  have hInt22 : (0 : Int) * 1007482458120447209 ≤ (198087754870000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 198087754870000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G032082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G032082P07LogValue.lo = N3.frac (538778871539) (1099511627776) := rfl
  have hBridge25 : q11EdgeS002G032082P07LogValue.hi = N3.frac (269389435771) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (538778871539 : Int) * (2199023255552 : Int) = (538778871539 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G032082P07LogValue.lo) = N3.frac (538778871539) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (269389435771 : Int) * (1099511627776 : Int) = (269389435771 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G032082P07LogValue.hi) = N3.frac (269389435771) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G032082P07AtanValue.lo = N3.frac (389307083541) (274877906944) := rfl
  have hBridge37 : q11EdgeS002G032082P07AtanValue.hi = N3.frac (778614167083) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((538778871539 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1660244384013 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G032082P07LogValue.lo) - (1 : Rat)) = N3.frac (-1660244384013) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (629676536325279505625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1384673346854723325295832596480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (794911480878003574427 : Int) * (-1660244384013 : Int) * (1384673346854723325295832596480000 : Int) = (-1319747321915162672825766814435551 : Int) * 629676536325279505625 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS002G032082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G032082P07LogValue.lo) - (1 : Rat))) = N3.frac (-1319747321915162672825766814435551) (1384673346854723325295832596480000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1007482458120447209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2163552104460505195774738432 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (198087754870000000 : Int) * (389307083541 : Int) * (2163552104460505195774738432 : Int) = (602476297918939215583359375 : Int) * 1007482458120447209 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS002G032082Y * q11EdgeS002G032082P07AtanValue.lo) = N3.frac (602476297918939215583359375) (2163552104460505195774738432) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1384673346854723325295832596480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2163552104460505195774738432 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (1384673346854723325295832596480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-1319747321915162672825766814435551 : Int) * 2163552104460505195774738432 + (602476297918939215583359375 : Int) * 1384673346854723325295832596480000) * (1384673346854723325295832596480000 : Int) = (-934162491247041574852416814435551 : Int) * 1384673346854723325295832596480000 * 2163552104460505195774738432 := rfl
  have hBridge57 : ((q11EdgeS002G032082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G032082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS002G032082Y * q11EdgeS002G032082P07AtanValue.lo)) = N3.frac (-934162491247041574852416814435551) (1384673346854723325295832596480000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((269389435771 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-830122192005 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G032082P07LogValue.hi) - (1 : Rat)) = N3.frac (-830122192005) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (629676536325279505625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (138467334685472332529583259648000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (794911480878003574427 : Int) * (-830122192005 : Int) * (138467334685472332529583259648000 : Int) = (-131974732191277793838313280371227 : Int) * 629676536325279505625 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS002G032082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G032082P07LogValue.hi) - (1 : Rat))) = N3.frac (-131974732191277793838313280371227) (138467334685472332529583259648000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1007482458120447209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4327104208921010391549476864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (198087754870000000 : Int) * (778614167083 : Int) * (4327104208921010391549476864 : Int) = (1204952595839425991751640625 : Int) * 1007482458120447209 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS002G032082Y * q11EdgeS002G032082P07AtanValue.hi) = N3.frac (1204952595839425991751640625) (4327104208921010391549476864) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (138467334685472332529583259648000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4327104208921010391549476864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (138467334685472332529583259648000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-131974732191277793838313280371227 : Int) * 4327104208921010391549476864 + (1204952595839425991751640625 : Int) * 138467334685472332529583259648000) * (138467334685472332529583259648000 : Int) = (-93416249124416162102260780371227 : Int) * 138467334685472332529583259648000 * 4327104208921010391549476864 := rfl
  have hBridge77 : ((q11EdgeS002G032082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G032082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS002G032082Y * q11EdgeS002G032082P07AtanValue.hi)) = N3.frac (-93416249124416162102260780371227) (138467334685472332529583259648000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1384673346854723325295832596480000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-741779657774 : Int) * 1384673346854723325295832596480000 ≤ (-934162491247041574852416814435551 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 357833423070622117663022382055424 rfl
  have hInt80 : (-934162491247041574852416814435551 : Int) * 1099511627776 < ((-741779657774 : Int)+1) * 1384673346854723325295832596480000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1026839923784101207632810214424575 rfl
  have hBridge81 : (rdn ((q11EdgeS002G032082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G032082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS002G032082Y * q11EdgeS002G032082P07AtanValue.lo))) = N3.frac (-741779657774) 1099511627776 := root129_rdn_cert (-741779657774 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (138467334685472332529583259648000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-741779657771 : Int)-1) * 138467334685472332529583259648000 < (-93416249124416162102260780371227 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 75502945269420611861828859854847 rfl
  have hInt84 : (-93416249124416162102260780371227 : Int) * 1099511627776 ≤ (-741779657771 : Int) * 138467334685472332529583259648000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 62964389416051720667754399793152 rfl
  have hBridge85 : (rup ((q11EdgeS002G032082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G032082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS002G032082Y * q11EdgeS002G032082P07AtanValue.hi))) = N3.frac (-741779657771) 1099511627776 := root129_rup_cert (-741779657771 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G032082P07.g.lo = N3.frac (-370889828887) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-741779657774 : Int) * 549755813888 = (-370889828887 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G032082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G032082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS002G032082Y * q11EdgeS002G032082P07AtanValue.lo))) = q11EdgeS002G032082P07.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G032082P07.g.hi = N3.frac (-741779657771) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-741779657771 : Int) * 1099511627776 = (-741779657771 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G032082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G032082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS002G032082Y * q11EdgeS002G032082P07AtanValue.hi))) = q11EdgeS002G032082P07.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G032082P07.l.lo = N3.frac (538778871539) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (538778871539 : Int) * 2199023255552 = (538778871539 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G032082P07LogValue.lo) = q11EdgeS002G032082P07.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G032082P07.l.hi = N3.frac (269389435771) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (269389435771 : Int) * 1099511627776 = (269389435771 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G032082P07LogValue.hi) = q11EdgeS002G032082P07.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G032082P07.a.lo = N3.frac (389307083541) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (389307083541 : Int) * 274877906944 = (389307083541 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS002G032082P07AtanValue.lo = q11EdgeS002G032082P07.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G032082P07.a.hi = N3.frac (778614167083) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (778614167083 : Int) * 549755813888 = (778614167083 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS002G032082P07AtanValue.hi = q11EdgeS002G032082P07.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G032082P07_exact : edge (q11EdgeS002G032082X - pinnedEdge 7) q11EdgeS002G032082Y = q11EdgeS002G032082P07 := by
  rw [q11EdgeS002G032082P07U_exact]
  exact q11EdgeS002G032082P07AtU_exact

end Li2Lean.P0.Q11Data
end
