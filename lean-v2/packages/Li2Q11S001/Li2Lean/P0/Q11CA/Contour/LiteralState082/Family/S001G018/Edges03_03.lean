/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S001G018.Coordinates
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
def q11EdgeS001G018082P03U : Rat := ((2224796566973184710199 : Rat) / 1252519908445324161250)
def q11EdgeS001G018082P03LogArgument : Rat := ((4966238079263323902129875483433111614619601 : Rat) / 1568806121051883219156367938593016001562500)
def q11EdgeS001G018082P03AtanArgument : Rat := ((2224796566973184710199 : Rat) / 128523596462500000000)
theorem q11EdgeS001G018082P03U_exact : q11EdgeS001G018082X - pinnedEdge 3 = q11EdgeS001G018082P03U := by
  have hBridge1 : q11EdgeS001G018082X = N3.frac (12030486039006049243921) (5010079633781296645000) := rfl
  have hBridge2 : pinnedEdge 3 = N3.frac (20) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5010079633781296645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1252519908445324161250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12030486039006049243921 : Int) * 32 - (20 : Int) * 5010079633781296645000) * (1252519908445324161250 : Int) = (2224796566973184710199 : Int) * 5010079633781296645000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G018082X - pinnedEdge 3) = N3.frac (2224796566973184710199) (1252519908445324161250) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G018082P03U = N3.frac (2224796566973184710199) (1252519908445324161250) := rfl
  have hInt9 : (1252519908445324161250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1252519908445324161250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2224796566973184710199 : Int) * 1252519908445324161250 = (2224796566973184710199 : Int) * 1252519908445324161250 := rfl
  have hBridge12 : (q11EdgeS001G018082X - pinnedEdge 3) = q11EdgeS001G018082P03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G018082P03LogArgument_exact : q11EdgeS001G018082P03U ^ 2 + q11EdgeS001G018082Y ^ 2 = q11EdgeS001G018082P03LogArgument := by
  have hBridge1 : q11EdgeS001G018082P03U = N3.frac (2224796566973184710199) (1252519908445324161250) := rfl
  have hInt2 : (1252519908445324161250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1252519908445324161250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1568806121051883219156367938593016001562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2224796566973184710199 : Int) * (2224796566973184710199 : Int) * (1568806121051883219156367938593016001562500 : Int) = (4949719764415668359615969233433111614619601 : Int) * 1252519908445324161250 * 1252519908445324161250 := rfl
  have hBridge6 : (q11EdgeS001G018082P03U * q11EdgeS001G018082P03U) = N3.frac (4949719764415668359615969233433111614619601) (1568806121051883219156367938593016001562500) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G018082P03U ^ 2) = (q11EdgeS001G018082P03U * q11EdgeS001G018082P03U) := pow_two q11EdgeS001G018082P03U
  have hBridge8 : (q11EdgeS001G018082P03U ^ 2) = N3.frac (4949719764415668359615969233433111614619601) (1568806121051883219156367938593016001562500) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G018082Y = N3.frac (102818877170000000) (1002015926756259329) := rfl
  have hInt10 : (1002015926756259329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1002015926756259329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1004035917473205260260075480699530241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (102818877170000000 : Int) * (102818877170000000 : Int) * (1004035917473205260260075480699530241 : Int) = (10571721502499547208900000000000000 : Int) * 1002015926756259329 * 1002015926756259329 := rfl
  have hBridge14 : (q11EdgeS001G018082Y * q11EdgeS001G018082Y) = N3.frac (10571721502499547208900000000000000) (1004035917473205260260075480699530241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G018082Y ^ 2) = (q11EdgeS001G018082Y * q11EdgeS001G018082Y) := pow_two q11EdgeS001G018082Y
  have hBridge16 : (q11EdgeS001G018082Y ^ 2) = N3.frac (10571721502499547208900000000000000) (1004035917473205260260075480699530241) := hBridge15.trans hBridge14
  have hInt17 : (1568806121051883219156367938593016001562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1004035917473205260260075480699530241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1568806121051883219156367938593016001562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((4949719764415668359615969233433111614619601 : Int) * 1004035917473205260260075480699530241 + (10571721502499547208900000000000000 : Int) * 1568806121051883219156367938593016001562500) * (1568806121051883219156367938593016001562500 : Int) = (4966238079263323902129875483433111614619601 : Int) * 1568806121051883219156367938593016001562500 * 1004035917473205260260075480699530241 := rfl
  have hBridge21 : ((q11EdgeS001G018082P03U ^ 2) + (q11EdgeS001G018082Y ^ 2)) = N3.frac (4966238079263323902129875483433111614619601) (1568806121051883219156367938593016001562500) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G018082P03LogArgument = N3.frac (4966238079263323902129875483433111614619601) (1568806121051883219156367938593016001562500) := rfl
  have hInt23 : (1568806121051883219156367938593016001562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1568806121051883219156367938593016001562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4966238079263323902129875483433111614619601 : Int) * 1568806121051883219156367938593016001562500 = (4966238079263323902129875483433111614619601 : Int) * 1568806121051883219156367938593016001562500 := rfl
  have hBridge26 : ((q11EdgeS001G018082P03U ^ 2) + (q11EdgeS001G018082Y ^ 2)) = q11EdgeS001G018082P03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G018082P03AtanArgument_exact : q11EdgeS001G018082P03U / q11EdgeS001G018082Y = q11EdgeS001G018082P03AtanArgument := by
  have hBridge1 : q11EdgeS001G018082P03U = N3.frac (2224796566973184710199) (1252519908445324161250) := rfl
  have hBridge2 : q11EdgeS001G018082Y = N3.frac (102818877170000000) (1002015926756259329) := rfl
  have hInt3 : (1252519908445324161250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1002015926756259329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (128523596462500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (102818877170000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (2224796566973184710199 : Int) * 1002015926756259329 * (128523596462500000000 : Int) = (2224796566973184710199 : Int) * 1252519908445324161250 * (102818877170000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G018082P03U / q11EdgeS001G018082Y) = N3.frac (2224796566973184710199) (128523596462500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G018082P03AtanArgument = N3.frac (2224796566973184710199) (128523596462500000000) := rfl
  have hInt10 : (128523596462500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (128523596462500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2224796566973184710199 : Int) * 128523596462500000000 = (2224796566973184710199 : Int) * 128523596462500000000 := rfl
  have hBridge13 : (q11EdgeS001G018082P03U / q11EdgeS001G018082Y) = q11EdgeS001G018082P03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G018082P03LogK : Int := 2
def q11EdgeS001G018082P03LogDown : Rat := ((870157956611 : Rat) / 1099511627776)
def q11EdgeS001G018082P03LogUp : Rat := ((217539489153 : Rat) / 274877906944)
def q11EdgeS001G018082P03LogY : Rat := ((-229353671165 : Rat) / 1969669584387)
theorem q11EdgeS001G018082P03LogK_exact : logRed q11EdgeS001G018082P03LogArgument = q11EdgeS001G018082P03LogK := by
  have hBridge1 : q11EdgeS001G018082P03LogArgument = N3.frac (4966238079263323902129875483433111614619601) (1568806121051883219156367938593016001562500) := rfl
  have hInt2 : (1568806121051883219156367938593016001562500 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-438914193152316282457358241464369055834599 : Int) * 4966238079263323902129875483433111614619601 + (1389433882435803209367262563096961059451494 : Int) * 1568806121051883219156367938593016001562500 = 1 := rfl
  have hBridge4 : q11EdgeS001G018082P03LogArgument.num = (4966238079263323902129875483433111614619601 : Int) ∧ q11EdgeS001G018082P03LogArgument.den = (1568806121051883219156367938593016001562500 : Nat) := N3.canonical hInt2 (-438914193152316282457358241464369055834599) (1389433882435803209367262563096961059451494) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 141 ≤ 4966238079263323902129875483433111614619601 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (4966238079263323902129875483433111614619601 : Nat) < 2 ^ (141 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 4966238079263323902129875483433111614619601 = 141 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1568806121051883219156367938593016001562500 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1568806121051883219156367938593016001562500 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1568806121051883219156367938593016001562500 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (1568806121051883219156367938593016001562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3137612242103766438312735877186032003125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4966238079263323902129875483433111614619601 : Int) * 1 * (3137612242103766438312735877186032003125000 : Int) = (4966238079263323902129875483433111614619601 : Int) * 1568806121051883219156367938593016001562500 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS001G018082P03LogArgument / pow2z (1 : Int)) = N3.frac (4966238079263323902129875483433111614619601) (3137612242103766438312735877186032003125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (3137612242103766438312735877186032003125000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3137612242103766438312735877186032003124999 rfl
  have hInt41 : (4 : Int) * 3137612242103766438312735877186032003125000 < (4966238079263323902129875483433111614619601 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2348265269374905953138682941555206831358802 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS001G018082P03LogArgument / pow2z (1 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (141 : Int) - 140 = 1 := rfl
  have he : (Nat.log2 q11EdgeS001G018082P03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G018082P03LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 4966238079263323902129875483433111614619601 : Int) - (Nat.log2 1568806121051883219156367938593016001562500 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS001G018082P03LogArgument (1) he hBridge42
theorem q11EdgeS001G018082P03LogDown_exact : rdn (q11EdgeS001G018082P03LogArgument / pow2z q11EdgeS001G018082P03LogK) = q11EdgeS001G018082P03LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G018082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G018082P03LogK]
  have hBridge8 : pow2z q11EdgeS001G018082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G018082P03LogArgument = N3.frac (4966238079263323902129875483433111614619601) (1568806121051883219156367938593016001562500) := rfl
  have hInt10 : (1568806121051883219156367938593016001562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6275224484207532876625471754372064006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4966238079263323902129875483433111614619601 : Int) * 1 * (6275224484207532876625471754372064006250000 : Int) = (4966238079263323902129875483433111614619601 : Int) * 1568806121051883219156367938593016001562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G018082P03LogArgument / pow2z q11EdgeS001G018082P03LogK) = N3.frac (4966238079263323902129875483433111614619601) (6275224484207532876625471754372064006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6275224484207532876625471754372064006250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (870157956611 : Int) * 6275224484207532876625471754372064006250000 ≤ (4966238079263323902129875483433111614619601 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 629726989124239211442951106086761726887376 rfl
  have hInt18 : (4966238079263323902129875483433111614619601 : Int) * 1099511627776 < ((870157956611 : Int)+1) * 6275224484207532876625471754372064006250000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5645497495083293665182520648285302279362623 rfl
  have hBridge19 : (rdn (q11EdgeS001G018082P03LogArgument / pow2z q11EdgeS001G018082P03LogK)) = N3.frac (870157956611) 1099511627776 := root129_rdn_cert (870157956611 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G018082P03LogDown = N3.frac (870157956611) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (870157956611 : Int) * 1099511627776 = (870157956611 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G018082P03LogArgument / pow2z q11EdgeS001G018082P03LogK)) = q11EdgeS001G018082P03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G018082P03LogUp_exact : rup (q11EdgeS001G018082P03LogArgument / pow2z q11EdgeS001G018082P03LogK) = q11EdgeS001G018082P03LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G018082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G018082P03LogK]
  have hBridge8 : pow2z q11EdgeS001G018082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G018082P03LogArgument = N3.frac (4966238079263323902129875483433111614619601) (1568806121051883219156367938593016001562500) := rfl
  have hInt10 : (1568806121051883219156367938593016001562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6275224484207532876625471754372064006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4966238079263323902129875483433111614619601 : Int) * 1 * (6275224484207532876625471754372064006250000 : Int) = (4966238079263323902129875483433111614619601 : Int) * 1568806121051883219156367938593016001562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G018082P03LogArgument / pow2z q11EdgeS001G018082P03LogK) = N3.frac (4966238079263323902129875483433111614619601) (6275224484207532876625471754372064006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6275224484207532876625471754372064006250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((870157956612 : Int)-1) * 6275224484207532876625471754372064006250000 < (4966238079263323902129875483433111614619601 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 629726989124239211442951106086761726887375 rfl
  have hInt18 : (4966238079263323902129875483433111614619601 : Int) * 1099511627776 ≤ (870157956612 : Int) * 6275224484207532876625471754372064006250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5645497495083293665182520648285302279362624 rfl
  have hBridge19 : (rup (q11EdgeS001G018082P03LogArgument / pow2z q11EdgeS001G018082P03LogK)) = N3.frac (870157956612) 1099511627776 := root129_rup_cert (870157956612 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G018082P03LogUp = N3.frac (217539489153) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (870157956612 : Int) * 274877906944 = (217539489153 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G018082P03LogArgument / pow2z q11EdgeS001G018082P03LogK)) = q11EdgeS001G018082P03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G018082P03LogY_exact : logCoordinate q11EdgeS001G018082P03LogDown = q11EdgeS001G018082P03LogY := by
  have hBridge1 : q11EdgeS001G018082P03LogDown = N3.frac (870157956611) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((870157956611 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-229353671165 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS001G018082P03LogDown - (1 : Rat)) = N3.frac (-229353671165) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((870157956611 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1969669584387 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS001G018082P03LogDown + (1 : Rat)) = N3.frac (1969669584387) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1969669584387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1969669584387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-229353671165 : Int) * 1099511627776 * (1969669584387 : Int) = (-229353671165 : Int) * 1099511627776 * (1969669584387 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G018082P03LogDown - (1 : Rat)) / (q11EdgeS001G018082P03LogDown + (1 : Rat))) = N3.frac (-229353671165) (1969669584387) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G018082P03LogDown = ((q11EdgeS001G018082P03LogDown - (1 : Rat)) / (q11EdgeS001G018082P03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G018082P03LogDown = N3.frac (-229353671165) (1969669584387) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G018082P03LogY = N3.frac (-229353671165) (1969669584387) := rfl
  have hInt23 : (1969669584387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1969669584387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-229353671165 : Int) * 1969669584387 = (-229353671165 : Int) * 1969669584387 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G018082P03LogDown = q11EdgeS001G018082P03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G018082P03LogH0 : Rat := ((67982791456279086453069494538830799000206246143924919071720988488693746692663654044492252519834826467452191025385380706641148 : Rat) / 67674415127029809599317972129780338440356330492647259608691510508351701952582506171638260275581382150351223096114398006748373)
def q11EdgeS001G018082P03LogH1 : Rat := ((5862321636554177045941477765945688707204804430224999160657740453266146007711028835622038409023245999 : Rat) / 17443665655126266404688208604728632990076019279811843621769319119505530678929248019293556261930468717)
def q11EdgeS001G018082P03LogH2 : Rat := ((4540265906136606273512843393664970503331829826899982328104984133240963388768 : Rat) / 22481278258310262274022475025129668180218290748489850497657240904336448869465)
def q11EdgeS001G018082P03LogH3 : Rat := ((167329488397843463295058433513758376448050257133671 : Rat) / 1158948771708535231562435423730593331449523674824797)
def q11EdgeS001G018082P03LogH4 : Rat := ((4794334327393733003104276 : Rat) / 42675580988251830455823459)
def q11EdgeS001G018082P03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G018082P03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G018082P03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G018082P03LogP1 : Rat := ((52603106476862952457225 : Rat) / 3879598271659257314165769)
def q11EdgeS001G018082P03LogP2 : Rat := ((2767086811016181098559009707921630665454700625 : Rat) / 15051282749461496513797862645851861447396411361361)
def q11EdgeS001G018082P03LogP3 : Rat := ((145557362150607328449319540513156295892573952662061793326270493265625 : Rat) / 58392930541065616296162272792544592675891664281791819474434391959315451609)
def q11EdgeS001G018082P03LogP4 : Rat := ((7656769419699698729820515563972389258031865252567596027113070019814408053996083908375390625 : Rat) / 226541112404237226034911800061410818052935315322231735347653495058513385440639584666150081323772321)
def q11EdgeS001G018082P03LogP5 : Rat := ((402769857053251412215005628921345606953515176073970678888636707375549108119780281987955652314227012597562978515625 : Rat) / 878888508143244280510623014672471927796835460943470904008980655952619505877694885345951432150407560394171728520966207879849)
def q11EdgeS001G018082P03LogP6 : Rat := ((21186945676243054876583573406935528479265486507274962241225323590267614732151701718873357722219929091323888655320660307044248476806640625 : Rat) / 3409734337173713608329326865577823060632161592926762430612546472845479140331926175719242538515244488633400671673917233218539584297905933779620688881)
theorem q11EdgeS001G018082P03LogH6_exact : hsum (q11EdgeS001G018082P03LogY ^ 2) 6 0 = q11EdgeS001G018082P03LogH6 := by
  have hBridge1 : q11EdgeS001G018082P03LogY = N3.frac (-229353671165) (1969669584387) := rfl
  have hInt2 : (1969669584387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1969669584387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3879598271659257314165769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-229353671165 : Int) * (-229353671165 : Int) * (3879598271659257314165769 : Int) = (52603106476862952457225 : Int) * 1969669584387 * 1969669584387 := rfl
  have hBridge6 : (q11EdgeS001G018082P03LogY * q11EdgeS001G018082P03LogY) = N3.frac (52603106476862952457225) (3879598271659257314165769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G018082P03LogY ^ 2) = (q11EdgeS001G018082P03LogY * q11EdgeS001G018082P03LogY) := pow_two q11EdgeS001G018082P03LogY
  have hBridge8 : (q11EdgeS001G018082P03LogY ^ 2) = N3.frac (52603106476862952457225) (3879598271659257314165769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G018082P03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G018082P03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G018082P03LogH5_exact : hsum (q11EdgeS001G018082P03LogY ^ 2) 5 1 = q11EdgeS001G018082P03LogH5 := by
  have hBridge1 : q11EdgeS001G018082P03LogY = N3.frac (-229353671165) (1969669584387) := rfl
  have hInt2 : (1969669584387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1969669584387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3879598271659257314165769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-229353671165 : Int) * (-229353671165 : Int) * (3879598271659257314165769 : Int) = (52603106476862952457225 : Int) * 1969669584387 * 1969669584387 := rfl
  have hBridge6 : (q11EdgeS001G018082P03LogY * q11EdgeS001G018082P03LogY) = N3.frac (52603106476862952457225) (3879598271659257314165769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G018082P03LogY ^ 2) = (q11EdgeS001G018082P03LogY * q11EdgeS001G018082P03LogY) := pow_two q11EdgeS001G018082P03LogY
  have hBridge8 : (q11EdgeS001G018082P03LogY ^ 2) = N3.frac (52603106476862952457225) (3879598271659257314165769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G018082P03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G018082P03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3879598271659257314165769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (52603106476862952457225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3879598271659257314165769 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G018082P03LogY ^ 2) * q11EdgeS001G018082P03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G018082P03LogY ^ 2) * q11EdgeS001G018082P03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G018082P03LogY ^ 2) * q11EdgeS001G018082P03LogH6)) = q11EdgeS001G018082P03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G018082P03LogY ^ 2) 5 0 q11EdgeS001G018082P03LogH6 q11EdgeS001G018082P03LogH5 q11EdgeS001G018082P03LogH6_exact hBridge32
theorem q11EdgeS001G018082P03LogH4_exact : hsum (q11EdgeS001G018082P03LogY ^ 2) 4 2 = q11EdgeS001G018082P03LogH4 := by
  have hBridge1 : q11EdgeS001G018082P03LogY = N3.frac (-229353671165) (1969669584387) := rfl
  have hInt2 : (1969669584387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1969669584387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3879598271659257314165769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-229353671165 : Int) * (-229353671165 : Int) * (3879598271659257314165769 : Int) = (52603106476862952457225 : Int) * 1969669584387 * 1969669584387 := rfl
  have hBridge6 : (q11EdgeS001G018082P03LogY * q11EdgeS001G018082P03LogY) = N3.frac (52603106476862952457225) (3879598271659257314165769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G018082P03LogY ^ 2) = (q11EdgeS001G018082P03LogY * q11EdgeS001G018082P03LogY) := pow_two q11EdgeS001G018082P03LogY
  have hBridge8 : (q11EdgeS001G018082P03LogY ^ 2) = N3.frac (52603106476862952457225) (3879598271659257314165769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G018082P03LogH4 = N3.frac (4794334327393733003104276) (42675580988251830455823459) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G018082P03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3879598271659257314165769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (42675580988251830455823459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (52603106476862952457225 : Int) * (1 : Int) * (42675580988251830455823459 : Int) = (52603106476862952457225 : Int) * 3879598271659257314165769 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G018082P03LogY ^ 2) * q11EdgeS001G018082P03LogH5) = N3.frac (52603106476862952457225) (42675580988251830455823459) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (42675580988251830455823459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (42675580988251830455823459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 42675580988251830455823459 + (52603106476862952457225 : Int) * 9) * (42675580988251830455823459 : Int) = (4794334327393733003104276 : Int) * 9 * 42675580988251830455823459 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G018082P03LogY ^ 2) * q11EdgeS001G018082P03LogH5)) = N3.frac (4794334327393733003104276) (42675580988251830455823459) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (42675580988251830455823459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (42675580988251830455823459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4794334327393733003104276 : Int) * 42675580988251830455823459 = (4794334327393733003104276 : Int) * 42675580988251830455823459 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G018082P03LogY ^ 2) * q11EdgeS001G018082P03LogH5)) = q11EdgeS001G018082P03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G018082P03LogY ^ 2) 4 1 q11EdgeS001G018082P03LogH5 q11EdgeS001G018082P03LogH4 q11EdgeS001G018082P03LogH5_exact hBridge32
theorem q11EdgeS001G018082P03LogH3_exact : hsum (q11EdgeS001G018082P03LogY ^ 2) 3 3 = q11EdgeS001G018082P03LogH3 := by
  have hBridge1 : q11EdgeS001G018082P03LogY = N3.frac (-229353671165) (1969669584387) := rfl
  have hInt2 : (1969669584387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1969669584387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3879598271659257314165769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-229353671165 : Int) * (-229353671165 : Int) * (3879598271659257314165769 : Int) = (52603106476862952457225 : Int) * 1969669584387 * 1969669584387 := rfl
  have hBridge6 : (q11EdgeS001G018082P03LogY * q11EdgeS001G018082P03LogY) = N3.frac (52603106476862952457225) (3879598271659257314165769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G018082P03LogY ^ 2) = (q11EdgeS001G018082P03LogY * q11EdgeS001G018082P03LogY) := pow_two q11EdgeS001G018082P03LogY
  have hBridge8 : (q11EdgeS001G018082P03LogY ^ 2) = N3.frac (52603106476862952457225) (3879598271659257314165769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G018082P03LogH3 = N3.frac (167329488397843463295058433513758376448050257133671) (1158948771708535231562435423730593331449523674824797) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G018082P03LogH4 = N3.frac (4794334327393733003104276) (42675580988251830455823459) := rfl
  have hInt19 : (3879598271659257314165769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (42675580988251830455823459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (165564110244076461651776489104370475921360524974971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (52603106476862952457225 : Int) * (4794334327393733003104276 : Int) * (165564110244076461651776489104370475921360524974971 : Int) = (252196879109571663325992058483985789527104594100 : Int) * 3879598271659257314165769 * 42675580988251830455823459 := rfl
  have hBridge23 : ((q11EdgeS001G018082P03LogY ^ 2) * q11EdgeS001G018082P03LogH4) = N3.frac (252196879109571663325992058483985789527104594100) (165564110244076461651776489104370475921360524974971) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (165564110244076461651776489104370475921360524974971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1158948771708535231562435423730593331449523674824797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 165564110244076461651776489104370475921360524974971 + (252196879109571663325992058483985789527104594100 : Int) * 7) * (1158948771708535231562435423730593331449523674824797 : Int) = (167329488397843463295058433513758376448050257133671 : Int) * 7 * 165564110244076461651776489104370475921360524974971 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G018082P03LogY ^ 2) * q11EdgeS001G018082P03LogH4)) = N3.frac (167329488397843463295058433513758376448050257133671) (1158948771708535231562435423730593331449523674824797) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1158948771708535231562435423730593331449523674824797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1158948771708535231562435423730593331449523674824797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (167329488397843463295058433513758376448050257133671 : Int) * 1158948771708535231562435423730593331449523674824797 = (167329488397843463295058433513758376448050257133671 : Int) * 1158948771708535231562435423730593331449523674824797 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G018082P03LogY ^ 2) * q11EdgeS001G018082P03LogH4)) = q11EdgeS001G018082P03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G018082P03LogY ^ 2) 3 2 q11EdgeS001G018082P03LogH4 q11EdgeS001G018082P03LogH3 q11EdgeS001G018082P03LogH4_exact hBridge32
theorem q11EdgeS001G018082P03LogH2_exact : hsum (q11EdgeS001G018082P03LogY ^ 2) 2 4 = q11EdgeS001G018082P03LogH2 := by
  have hBridge1 : q11EdgeS001G018082P03LogY = N3.frac (-229353671165) (1969669584387) := rfl
  have hInt2 : (1969669584387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1969669584387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3879598271659257314165769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-229353671165 : Int) * (-229353671165 : Int) * (3879598271659257314165769 : Int) = (52603106476862952457225 : Int) * 1969669584387 * 1969669584387 := rfl
  have hBridge6 : (q11EdgeS001G018082P03LogY * q11EdgeS001G018082P03LogY) = N3.frac (52603106476862952457225) (3879598271659257314165769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G018082P03LogY ^ 2) = (q11EdgeS001G018082P03LogY * q11EdgeS001G018082P03LogY) := pow_two q11EdgeS001G018082P03LogY
  have hBridge8 : (q11EdgeS001G018082P03LogY ^ 2) = N3.frac (52603106476862952457225) (3879598271659257314165769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G018082P03LogH2 = N3.frac (4540265906136606273512843393664970503331829826899982328104984133240963388768) (22481278258310262274022475025129668180218290748489850497657240904336448869465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G018082P03LogH3 = N3.frac (167329488397843463295058433513758376448050257133671) (1158948771708535231562435423730593331449523674824797) := rfl
  have hInt19 : (3879598271659257314165769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1158948771708535231562435423730593331449523674824797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4496255651662052454804495005025933636043658149697970099531448180867289773893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (52603106476862952457225 : Int) * (167329488397843463295058433513758376448050257133671 : Int) * (4496255651662052454804495005025933636043658149697970099531448180867289773893 : Int) = (8802050894910763741669677727807373457634335440402445714707190474734722975 : Int) * 3879598271659257314165769 * 1158948771708535231562435423730593331449523674824797 := rfl
  have hBridge23 : ((q11EdgeS001G018082P03LogY ^ 2) * q11EdgeS001G018082P03LogH3) = N3.frac (8802050894910763741669677727807373457634335440402445714707190474734722975) (4496255651662052454804495005025933636043658149697970099531448180867289773893) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4496255651662052454804495005025933636043658149697970099531448180867289773893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (22481278258310262274022475025129668180218290748489850497657240904336448869465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4496255651662052454804495005025933636043658149697970099531448180867289773893 + (8802050894910763741669677727807373457634335440402445714707190474734722975 : Int) * 5) * (22481278258310262274022475025129668180218290748489850497657240904336448869465 : Int) = (4540265906136606273512843393664970503331829826899982328104984133240963388768 : Int) * 5 * 4496255651662052454804495005025933636043658149697970099531448180867289773893 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G018082P03LogY ^ 2) * q11EdgeS001G018082P03LogH3)) = N3.frac (4540265906136606273512843393664970503331829826899982328104984133240963388768) (22481278258310262274022475025129668180218290748489850497657240904336448869465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (22481278258310262274022475025129668180218290748489850497657240904336448869465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (22481278258310262274022475025129668180218290748489850497657240904336448869465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4540265906136606273512843393664970503331829826899982328104984133240963388768 : Int) * 22481278258310262274022475025129668180218290748489850497657240904336448869465 = (4540265906136606273512843393664970503331829826899982328104984133240963388768 : Int) * 22481278258310262274022475025129668180218290748489850497657240904336448869465 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G018082P03LogY ^ 2) * q11EdgeS001G018082P03LogH3)) = q11EdgeS001G018082P03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G018082P03LogY ^ 2) 2 3 q11EdgeS001G018082P03LogH3 q11EdgeS001G018082P03LogH2 q11EdgeS001G018082P03LogH3_exact hBridge32
theorem q11EdgeS001G018082P03LogH1_exact : hsum (q11EdgeS001G018082P03LogY ^ 2) 1 5 = q11EdgeS001G018082P03LogH1 := by
  have hBridge1 : q11EdgeS001G018082P03LogY = N3.frac (-229353671165) (1969669584387) := rfl
  have hInt2 : (1969669584387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1969669584387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3879598271659257314165769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-229353671165 : Int) * (-229353671165 : Int) * (3879598271659257314165769 : Int) = (52603106476862952457225 : Int) * 1969669584387 * 1969669584387 := rfl
  have hBridge6 : (q11EdgeS001G018082P03LogY * q11EdgeS001G018082P03LogY) = N3.frac (52603106476862952457225) (3879598271659257314165769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G018082P03LogY ^ 2) = (q11EdgeS001G018082P03LogY * q11EdgeS001G018082P03LogY) := pow_two q11EdgeS001G018082P03LogY
  have hBridge8 : (q11EdgeS001G018082P03LogY ^ 2) = N3.frac (52603106476862952457225) (3879598271659257314165769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G018082P03LogH1 = N3.frac (5862321636554177045941477765945688707204804430224999160657740453266146007711028835622038409023245999) (17443665655126266404688208604728632990076019279811843621769319119505530678929248019293556261930468717) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G018082P03LogH2 = N3.frac (4540265906136606273512843393664970503331829826899982328104984133240963388768) (22481278258310262274022475025129668180218290748489850497657240904336448869465) := rfl
  have hInt19 : (3879598271659257314165769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (22481278258310262274022475025129668180218290748489850497657240904336448869465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (17443665655126266404688208604728632990076019279811843621769319119505530678929248019293556261930468717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (52603106476862952457225 : Int) * (4540265906136606273512843393664970503331829826899982328104984133240963388768 : Int) * (17443665655126266404688208604728632990076019279811843621769319119505530678929248019293556261930468717 : Int) = (47766418178754911045408231036144377179464670287717953401300746764302448067946162524186321713089760 : Int) * 3879598271659257314165769 * 22481278258310262274022475025129668180218290748489850497657240904336448869465 := rfl
  have hBridge23 : ((q11EdgeS001G018082P03LogY ^ 2) * q11EdgeS001G018082P03LogH2) = N3.frac (47766418178754911045408231036144377179464670287717953401300746764302448067946162524186321713089760) (17443665655126266404688208604728632990076019279811843621769319119505530678929248019293556261930468717) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (17443665655126266404688208604728632990076019279811843621769319119505530678929248019293556261930468717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (17443665655126266404688208604728632990076019279811843621769319119505530678929248019293556261930468717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 17443665655126266404688208604728632990076019279811843621769319119505530678929248019293556261930468717 + (47766418178754911045408231036144377179464670287717953401300746764302448067946162524186321713089760 : Int) * 3) * (17443665655126266404688208604728632990076019279811843621769319119505530678929248019293556261930468717 : Int) = (5862321636554177045941477765945688707204804430224999160657740453266146007711028835622038409023245999 : Int) * 3 * 17443665655126266404688208604728632990076019279811843621769319119505530678929248019293556261930468717 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G018082P03LogY ^ 2) * q11EdgeS001G018082P03LogH2)) = N3.frac (5862321636554177045941477765945688707204804430224999160657740453266146007711028835622038409023245999) (17443665655126266404688208604728632990076019279811843621769319119505530678929248019293556261930468717) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (17443665655126266404688208604728632990076019279811843621769319119505530678929248019293556261930468717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (17443665655126266404688208604728632990076019279811843621769319119505530678929248019293556261930468717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5862321636554177045941477765945688707204804430224999160657740453266146007711028835622038409023245999 : Int) * 17443665655126266404688208604728632990076019279811843621769319119505530678929248019293556261930468717 = (5862321636554177045941477765945688707204804430224999160657740453266146007711028835622038409023245999 : Int) * 17443665655126266404688208604728632990076019279811843621769319119505530678929248019293556261930468717 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G018082P03LogY ^ 2) * q11EdgeS001G018082P03LogH2)) = q11EdgeS001G018082P03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G018082P03LogY ^ 2) 1 4 q11EdgeS001G018082P03LogH2 q11EdgeS001G018082P03LogH1 q11EdgeS001G018082P03LogH2_exact hBridge32
theorem q11EdgeS001G018082P03LogH0_exact : hsum (q11EdgeS001G018082P03LogY ^ 2) 0 6 = q11EdgeS001G018082P03LogH0 := by
  have hBridge1 : q11EdgeS001G018082P03LogY = N3.frac (-229353671165) (1969669584387) := rfl
  have hInt2 : (1969669584387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1969669584387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3879598271659257314165769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-229353671165 : Int) * (-229353671165 : Int) * (3879598271659257314165769 : Int) = (52603106476862952457225 : Int) * 1969669584387 * 1969669584387 := rfl
  have hBridge6 : (q11EdgeS001G018082P03LogY * q11EdgeS001G018082P03LogY) = N3.frac (52603106476862952457225) (3879598271659257314165769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G018082P03LogY ^ 2) = (q11EdgeS001G018082P03LogY * q11EdgeS001G018082P03LogY) := pow_two q11EdgeS001G018082P03LogY
  have hBridge8 : (q11EdgeS001G018082P03LogY ^ 2) = N3.frac (52603106476862952457225) (3879598271659257314165769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G018082P03LogH0 = N3.frac (67982791456279086453069494538830799000206246143924919071720988488693746692663654044492252519834826467452191025385380706641148) (67674415127029809599317972129780338440356330492647259608691510508351701952582506171638260275581382150351223096114398006748373) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G018082P03LogH1 = N3.frac (5862321636554177045941477765945688707204804430224999160657740453266146007711028835622038409023245999) (17443665655126266404688208604728632990076019279811843621769319119505530678929248019293556261930468717) := rfl
  have hInt19 : (3879598271659257314165769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (17443665655126266404688208604728632990076019279811843621769319119505530678929248019293556261930468717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (67674415127029809599317972129780338440356330492647259608691510508351701952582506171638260275581382150351223096114398006748373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (52603106476862952457225 : Int) * (5862321636554177045941477765945688707204804430224999160657740453266146007711028835622038409023245999 : Int) * (67674415127029809599317972129780338440356330492647259608691510508351701952582506171638260275581382150351223096114398006748373 : Int) = (308376329249276853751522409050460559849915651277659463029477980342044740081147872853992244253444317100967929270982699892775 : Int) * 3879598271659257314165769 * 17443665655126266404688208604728632990076019279811843621769319119505530678929248019293556261930468717 := rfl
  have hBridge23 : ((q11EdgeS001G018082P03LogY ^ 2) * q11EdgeS001G018082P03LogH1) = N3.frac (308376329249276853751522409050460559849915651277659463029477980342044740081147872853992244253444317100967929270982699892775) (67674415127029809599317972129780338440356330492647259608691510508351701952582506171638260275581382150351223096114398006748373) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (67674415127029809599317972129780338440356330492647259608691510508351701952582506171638260275581382150351223096114398006748373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (67674415127029809599317972129780338440356330492647259608691510508351701952582506171638260275581382150351223096114398006748373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 67674415127029809599317972129780338440356330492647259608691510508351701952582506171638260275581382150351223096114398006748373 + (308376329249276853751522409050460559849915651277659463029477980342044740081147872853992244253444317100967929270982699892775 : Int) * 1) * (67674415127029809599317972129780338440356330492647259608691510508351701952582506171638260275581382150351223096114398006748373 : Int) = (67982791456279086453069494538830799000206246143924919071720988488693746692663654044492252519834826467452191025385380706641148 : Int) * 1 * 67674415127029809599317972129780338440356330492647259608691510508351701952582506171638260275581382150351223096114398006748373 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G018082P03LogY ^ 2) * q11EdgeS001G018082P03LogH1)) = N3.frac (67982791456279086453069494538830799000206246143924919071720988488693746692663654044492252519834826467452191025385380706641148) (67674415127029809599317972129780338440356330492647259608691510508351701952582506171638260275581382150351223096114398006748373) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (67674415127029809599317972129780338440356330492647259608691510508351701952582506171638260275581382150351223096114398006748373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (67674415127029809599317972129780338440356330492647259608691510508351701952582506171638260275581382150351223096114398006748373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (67982791456279086453069494538830799000206246143924919071720988488693746692663654044492252519834826467452191025385380706641148 : Int) * 67674415127029809599317972129780338440356330492647259608691510508351701952582506171638260275581382150351223096114398006748373 = (67982791456279086453069494538830799000206246143924919071720988488693746692663654044492252519834826467452191025385380706641148 : Int) * 67674415127029809599317972129780338440356330492647259608691510508351701952582506171638260275581382150351223096114398006748373 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G018082P03LogY ^ 2) * q11EdgeS001G018082P03LogH1)) = q11EdgeS001G018082P03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G018082P03LogY ^ 2) 0 5 q11EdgeS001G018082P03LogH1 q11EdgeS001G018082P03LogH0 q11EdgeS001G018082P03LogH1_exact hBridge32
theorem q11EdgeS001G018082P03LogP0_exact : (q11EdgeS001G018082P03LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G018082P03LogP0 := by
  have hBridge1 : q11EdgeS001G018082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G018082P03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G018082P03LogP1_exact : (q11EdgeS001G018082P03LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G018082P03LogP1 := by
  have hBridge1 : q11EdgeS001G018082P03LogP1 = N3.frac (52603106476862952457225) (3879598271659257314165769) := rfl
  have hBridge2 : q11EdgeS001G018082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G018082P03LogY = N3.frac (-229353671165) (1969669584387) := rfl
  have hInt4 : (1969669584387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1969669584387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3879598271659257314165769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-229353671165 : Int) * (-229353671165 : Int) * (3879598271659257314165769 : Int) = (52603106476862952457225 : Int) * 1969669584387 * 1969669584387 := rfl
  have hBridge8 : (q11EdgeS001G018082P03LogY * q11EdgeS001G018082P03LogY) = N3.frac (52603106476862952457225) (3879598271659257314165769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G018082P03LogY ^ 2) = (q11EdgeS001G018082P03LogY * q11EdgeS001G018082P03LogY) := pow_two q11EdgeS001G018082P03LogY
  have hBridge10 : (q11EdgeS001G018082P03LogY ^ 2) = N3.frac (52603106476862952457225) (3879598271659257314165769) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3879598271659257314165769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3879598271659257314165769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (52603106476862952457225 : Int) * (3879598271659257314165769 : Int) = (52603106476862952457225 : Int) * 1 * 3879598271659257314165769 := rfl
  have hBridge15 : (q11EdgeS001G018082P03LogP0 * (q11EdgeS001G018082P03LogY ^ 2)) = N3.frac (52603106476862952457225) (3879598271659257314165769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3879598271659257314165769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3879598271659257314165769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (52603106476862952457225 : Int) * 3879598271659257314165769 = (52603106476862952457225 : Int) * 3879598271659257314165769 := rfl
  have hBridge19 : (q11EdgeS001G018082P03LogP0 * (q11EdgeS001G018082P03LogY ^ 2)) = q11EdgeS001G018082P03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G018082P03LogY ^ 2) 0 q11EdgeS001G018082P03LogP0 q11EdgeS001G018082P03LogP1 q11EdgeS001G018082P03LogP0_exact hBridge19
theorem q11EdgeS001G018082P03LogP2_exact : (q11EdgeS001G018082P03LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G018082P03LogP2 := by
  have hBridge1 : q11EdgeS001G018082P03LogP2 = N3.frac (2767086811016181098559009707921630665454700625) (15051282749461496513797862645851861447396411361361) := rfl
  have hBridge2 : q11EdgeS001G018082P03LogP1 = N3.frac (52603106476862952457225) (3879598271659257314165769) := rfl
  have hBridge3 : q11EdgeS001G018082P03LogY = N3.frac (-229353671165) (1969669584387) := rfl
  have hInt4 : (1969669584387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1969669584387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3879598271659257314165769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-229353671165 : Int) * (-229353671165 : Int) * (3879598271659257314165769 : Int) = (52603106476862952457225 : Int) * 1969669584387 * 1969669584387 := rfl
  have hBridge8 : (q11EdgeS001G018082P03LogY * q11EdgeS001G018082P03LogY) = N3.frac (52603106476862952457225) (3879598271659257314165769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G018082P03LogY ^ 2) = (q11EdgeS001G018082P03LogY * q11EdgeS001G018082P03LogY) := pow_two q11EdgeS001G018082P03LogY
  have hBridge10 : (q11EdgeS001G018082P03LogY ^ 2) = N3.frac (52603106476862952457225) (3879598271659257314165769) := hBridge9.trans hBridge8
  have hInt11 : (3879598271659257314165769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3879598271659257314165769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (15051282749461496513797862645851861447396411361361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (52603106476862952457225 : Int) * (52603106476862952457225 : Int) * (15051282749461496513797862645851861447396411361361 : Int) = (2767086811016181098559009707921630665454700625 : Int) * 3879598271659257314165769 * 3879598271659257314165769 := rfl
  have hBridge15 : (q11EdgeS001G018082P03LogP1 * (q11EdgeS001G018082P03LogY ^ 2)) = N3.frac (2767086811016181098559009707921630665454700625) (15051282749461496513797862645851861447396411361361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (15051282749461496513797862645851861447396411361361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (15051282749461496513797862645851861447396411361361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2767086811016181098559009707921630665454700625 : Int) * 15051282749461496513797862645851861447396411361361 = (2767086811016181098559009707921630665454700625 : Int) * 15051282749461496513797862645851861447396411361361 := rfl
  have hBridge19 : (q11EdgeS001G018082P03LogP1 * (q11EdgeS001G018082P03LogY ^ 2)) = q11EdgeS001G018082P03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G018082P03LogY ^ 2) 1 q11EdgeS001G018082P03LogP1 q11EdgeS001G018082P03LogP2 q11EdgeS001G018082P03LogP1_exact hBridge19
theorem q11EdgeS001G018082P03LogP3_exact : (q11EdgeS001G018082P03LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G018082P03LogP3 := by
  have hBridge1 : q11EdgeS001G018082P03LogP3 = N3.frac (145557362150607328449319540513156295892573952662061793326270493265625) (58392930541065616296162272792544592675891664281791819474434391959315451609) := rfl
  have hBridge2 : q11EdgeS001G018082P03LogP2 = N3.frac (2767086811016181098559009707921630665454700625) (15051282749461496513797862645851861447396411361361) := rfl
  have hBridge3 : q11EdgeS001G018082P03LogY = N3.frac (-229353671165) (1969669584387) := rfl
  have hInt4 : (1969669584387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1969669584387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3879598271659257314165769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-229353671165 : Int) * (-229353671165 : Int) * (3879598271659257314165769 : Int) = (52603106476862952457225 : Int) * 1969669584387 * 1969669584387 := rfl
  have hBridge8 : (q11EdgeS001G018082P03LogY * q11EdgeS001G018082P03LogY) = N3.frac (52603106476862952457225) (3879598271659257314165769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G018082P03LogY ^ 2) = (q11EdgeS001G018082P03LogY * q11EdgeS001G018082P03LogY) := pow_two q11EdgeS001G018082P03LogY
  have hBridge10 : (q11EdgeS001G018082P03LogY ^ 2) = N3.frac (52603106476862952457225) (3879598271659257314165769) := hBridge9.trans hBridge8
  have hInt11 : (15051282749461496513797862645851861447396411361361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3879598271659257314165769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (58392930541065616296162272792544592675891664281791819474434391959315451609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2767086811016181098559009707921630665454700625 : Int) * (52603106476862952457225 : Int) * (58392930541065616296162272792544592675891664281791819474434391959315451609 : Int) = (145557362150607328449319540513156295892573952662061793326270493265625 : Int) * 15051282749461496513797862645851861447396411361361 * 3879598271659257314165769 := rfl
  have hBridge15 : (q11EdgeS001G018082P03LogP2 * (q11EdgeS001G018082P03LogY ^ 2)) = N3.frac (145557362150607328449319540513156295892573952662061793326270493265625) (58392930541065616296162272792544592675891664281791819474434391959315451609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (58392930541065616296162272792544592675891664281791819474434391959315451609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (58392930541065616296162272792544592675891664281791819474434391959315451609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (145557362150607328449319540513156295892573952662061793326270493265625 : Int) * 58392930541065616296162272792544592675891664281791819474434391959315451609 = (145557362150607328449319540513156295892573952662061793326270493265625 : Int) * 58392930541065616296162272792544592675891664281791819474434391959315451609 := rfl
  have hBridge19 : (q11EdgeS001G018082P03LogP2 * (q11EdgeS001G018082P03LogY ^ 2)) = q11EdgeS001G018082P03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G018082P03LogY ^ 2) 2 q11EdgeS001G018082P03LogP2 q11EdgeS001G018082P03LogP3 q11EdgeS001G018082P03LogP2_exact hBridge19
theorem q11EdgeS001G018082P03LogP4_exact : (q11EdgeS001G018082P03LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G018082P03LogP4 := by
  have hBridge1 : q11EdgeS001G018082P03LogP4 = N3.frac (7656769419699698729820515563972389258031865252567596027113070019814408053996083908375390625) (226541112404237226034911800061410818052935315322231735347653495058513385440639584666150081323772321) := rfl
  have hBridge2 : q11EdgeS001G018082P03LogP3 = N3.frac (145557362150607328449319540513156295892573952662061793326270493265625) (58392930541065616296162272792544592675891664281791819474434391959315451609) := rfl
  have hBridge3 : q11EdgeS001G018082P03LogY = N3.frac (-229353671165) (1969669584387) := rfl
  have hInt4 : (1969669584387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1969669584387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3879598271659257314165769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-229353671165 : Int) * (-229353671165 : Int) * (3879598271659257314165769 : Int) = (52603106476862952457225 : Int) * 1969669584387 * 1969669584387 := rfl
  have hBridge8 : (q11EdgeS001G018082P03LogY * q11EdgeS001G018082P03LogY) = N3.frac (52603106476862952457225) (3879598271659257314165769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G018082P03LogY ^ 2) = (q11EdgeS001G018082P03LogY * q11EdgeS001G018082P03LogY) := pow_two q11EdgeS001G018082P03LogY
  have hBridge10 : (q11EdgeS001G018082P03LogY ^ 2) = N3.frac (52603106476862952457225) (3879598271659257314165769) := hBridge9.trans hBridge8
  have hInt11 : (58392930541065616296162272792544592675891664281791819474434391959315451609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3879598271659257314165769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (226541112404237226034911800061410818052935315322231735347653495058513385440639584666150081323772321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (145557362150607328449319540513156295892573952662061793326270493265625 : Int) * (52603106476862952457225 : Int) * (226541112404237226034911800061410818052935315322231735347653495058513385440639584666150081323772321 : Int) = (7656769419699698729820515563972389258031865252567596027113070019814408053996083908375390625 : Int) * 58392930541065616296162272792544592675891664281791819474434391959315451609 * 3879598271659257314165769 := rfl
  have hBridge15 : (q11EdgeS001G018082P03LogP3 * (q11EdgeS001G018082P03LogY ^ 2)) = N3.frac (7656769419699698729820515563972389258031865252567596027113070019814408053996083908375390625) (226541112404237226034911800061410818052935315322231735347653495058513385440639584666150081323772321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (226541112404237226034911800061410818052935315322231735347653495058513385440639584666150081323772321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (226541112404237226034911800061410818052935315322231735347653495058513385440639584666150081323772321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7656769419699698729820515563972389258031865252567596027113070019814408053996083908375390625 : Int) * 226541112404237226034911800061410818052935315322231735347653495058513385440639584666150081323772321 = (7656769419699698729820515563972389258031865252567596027113070019814408053996083908375390625 : Int) * 226541112404237226034911800061410818052935315322231735347653495058513385440639584666150081323772321 := rfl
  have hBridge19 : (q11EdgeS001G018082P03LogP3 * (q11EdgeS001G018082P03LogY ^ 2)) = q11EdgeS001G018082P03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G018082P03LogY ^ 2) 3 q11EdgeS001G018082P03LogP3 q11EdgeS001G018082P03LogP4 q11EdgeS001G018082P03LogP3_exact hBridge19
theorem q11EdgeS001G018082P03LogP5_exact : (q11EdgeS001G018082P03LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G018082P03LogP5 := by
  have hBridge1 : q11EdgeS001G018082P03LogP5 = N3.frac (402769857053251412215005628921345606953515176073970678888636707375549108119780281987955652314227012597562978515625) (878888508143244280510623014672471927796835460943470904008980655952619505877694885345951432150407560394171728520966207879849) := rfl
  have hBridge2 : q11EdgeS001G018082P03LogP4 = N3.frac (7656769419699698729820515563972389258031865252567596027113070019814408053996083908375390625) (226541112404237226034911800061410818052935315322231735347653495058513385440639584666150081323772321) := rfl
  have hBridge3 : q11EdgeS001G018082P03LogY = N3.frac (-229353671165) (1969669584387) := rfl
  have hInt4 : (1969669584387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1969669584387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3879598271659257314165769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-229353671165 : Int) * (-229353671165 : Int) * (3879598271659257314165769 : Int) = (52603106476862952457225 : Int) * 1969669584387 * 1969669584387 := rfl
  have hBridge8 : (q11EdgeS001G018082P03LogY * q11EdgeS001G018082P03LogY) = N3.frac (52603106476862952457225) (3879598271659257314165769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G018082P03LogY ^ 2) = (q11EdgeS001G018082P03LogY * q11EdgeS001G018082P03LogY) := pow_two q11EdgeS001G018082P03LogY
  have hBridge10 : (q11EdgeS001G018082P03LogY ^ 2) = N3.frac (52603106476862952457225) (3879598271659257314165769) := hBridge9.trans hBridge8
  have hInt11 : (226541112404237226034911800061410818052935315322231735347653495058513385440639584666150081323772321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3879598271659257314165769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (878888508143244280510623014672471927796835460943470904008980655952619505877694885345951432150407560394171728520966207879849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7656769419699698729820515563972389258031865252567596027113070019814408053996083908375390625 : Int) * (52603106476862952457225 : Int) * (878888508143244280510623014672471927796835460943470904008980655952619505877694885345951432150407560394171728520966207879849 : Int) = (402769857053251412215005628921345606953515176073970678888636707375549108119780281987955652314227012597562978515625 : Int) * 226541112404237226034911800061410818052935315322231735347653495058513385440639584666150081323772321 * 3879598271659257314165769 := rfl
  have hBridge15 : (q11EdgeS001G018082P03LogP4 * (q11EdgeS001G018082P03LogY ^ 2)) = N3.frac (402769857053251412215005628921345606953515176073970678888636707375549108119780281987955652314227012597562978515625) (878888508143244280510623014672471927796835460943470904008980655952619505877694885345951432150407560394171728520966207879849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (878888508143244280510623014672471927796835460943470904008980655952619505877694885345951432150407560394171728520966207879849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (878888508143244280510623014672471927796835460943470904008980655952619505877694885345951432150407560394171728520966207879849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (402769857053251412215005628921345606953515176073970678888636707375549108119780281987955652314227012597562978515625 : Int) * 878888508143244280510623014672471927796835460943470904008980655952619505877694885345951432150407560394171728520966207879849 = (402769857053251412215005628921345606953515176073970678888636707375549108119780281987955652314227012597562978515625 : Int) * 878888508143244280510623014672471927796835460943470904008980655952619505877694885345951432150407560394171728520966207879849 := rfl
  have hBridge19 : (q11EdgeS001G018082P03LogP4 * (q11EdgeS001G018082P03LogY ^ 2)) = q11EdgeS001G018082P03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G018082P03LogY ^ 2) 4 q11EdgeS001G018082P03LogP4 q11EdgeS001G018082P03LogP5 q11EdgeS001G018082P03LogP4_exact hBridge19
theorem q11EdgeS001G018082P03LogP6_exact : (q11EdgeS001G018082P03LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G018082P03LogP6 := by
  have hBridge1 : q11EdgeS001G018082P03LogP6 = N3.frac (21186945676243054876583573406935528479265486507274962241225323590267614732151701718873357722219929091323888655320660307044248476806640625) (3409734337173713608329326865577823060632161592926762430612546472845479140331926175719242538515244488633400671673917233218539584297905933779620688881) := rfl
  have hBridge2 : q11EdgeS001G018082P03LogP5 = N3.frac (402769857053251412215005628921345606953515176073970678888636707375549108119780281987955652314227012597562978515625) (878888508143244280510623014672471927796835460943470904008980655952619505877694885345951432150407560394171728520966207879849) := rfl
  have hBridge3 : q11EdgeS001G018082P03LogY = N3.frac (-229353671165) (1969669584387) := rfl
  have hInt4 : (1969669584387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1969669584387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3879598271659257314165769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-229353671165 : Int) * (-229353671165 : Int) * (3879598271659257314165769 : Int) = (52603106476862952457225 : Int) * 1969669584387 * 1969669584387 := rfl
  have hBridge8 : (q11EdgeS001G018082P03LogY * q11EdgeS001G018082P03LogY) = N3.frac (52603106476862952457225) (3879598271659257314165769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G018082P03LogY ^ 2) = (q11EdgeS001G018082P03LogY * q11EdgeS001G018082P03LogY) := pow_two q11EdgeS001G018082P03LogY
  have hBridge10 : (q11EdgeS001G018082P03LogY ^ 2) = N3.frac (52603106476862952457225) (3879598271659257314165769) := hBridge9.trans hBridge8
  have hInt11 : (878888508143244280510623014672471927796835460943470904008980655952619505877694885345951432150407560394171728520966207879849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3879598271659257314165769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3409734337173713608329326865577823060632161592926762430612546472845479140331926175719242538515244488633400671673917233218539584297905933779620688881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (402769857053251412215005628921345606953515176073970678888636707375549108119780281987955652314227012597562978515625 : Int) * (52603106476862952457225 : Int) * (3409734337173713608329326865577823060632161592926762430612546472845479140331926175719242538515244488633400671673917233218539584297905933779620688881 : Int) = (21186945676243054876583573406935528479265486507274962241225323590267614732151701718873357722219929091323888655320660307044248476806640625 : Int) * 878888508143244280510623014672471927796835460943470904008980655952619505877694885345951432150407560394171728520966207879849 * 3879598271659257314165769 := rfl
  have hBridge15 : (q11EdgeS001G018082P03LogP5 * (q11EdgeS001G018082P03LogY ^ 2)) = N3.frac (21186945676243054876583573406935528479265486507274962241225323590267614732151701718873357722219929091323888655320660307044248476806640625) (3409734337173713608329326865577823060632161592926762430612546472845479140331926175719242538515244488633400671673917233218539584297905933779620688881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3409734337173713608329326865577823060632161592926762430612546472845479140331926175719242538515244488633400671673917233218539584297905933779620688881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3409734337173713608329326865577823060632161592926762430612546472845479140331926175719242538515244488633400671673917233218539584297905933779620688881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (21186945676243054876583573406935528479265486507274962241225323590267614732151701718873357722219929091323888655320660307044248476806640625 : Int) * 3409734337173713608329326865577823060632161592926762430612546472845479140331926175719242538515244488633400671673917233218539584297905933779620688881 = (21186945676243054876583573406935528479265486507274962241225323590267614732151701718873357722219929091323888655320660307044248476806640625 : Int) * 3409734337173713608329326865577823060632161592926762430612546472845479140331926175719242538515244488633400671673917233218539584297905933779620688881 := rfl
  have hBridge19 : (q11EdgeS001G018082P03LogP5 * (q11EdgeS001G018082P03LogY ^ 2)) = q11EdgeS001G018082P03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G018082P03LogY ^ 2) 5 q11EdgeS001G018082P03LogP5 q11EdgeS001G018082P03LogP6 q11EdgeS001G018082P03LogP5_exact hBridge19
def q11EdgeS001G018082P03LogPositive : QI := ⟨((633509864275 : Rat) / 549755813888), ((316754932139 : Rat) / 274877906944)⟩
theorem q11EdgeS001G018082P03LogPositive_exact : logPos q11EdgeS001G018082P03LogArgument q11EdgeS001G018082P03LogK = q11EdgeS001G018082P03LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G018082P03LogArgument q11EdgeS001G018082P03LogK q11EdgeS001G018082P03LogDown q11EdgeS001G018082P03LogUp q11EdgeS001G018082P03LogY q11EdgeS001G018082P03LogH0 q11EdgeS001G018082P03LogP6 q11EdgeS001G018082P03LogPositive
    q11EdgeS001G018082P03LogDown_exact q11EdgeS001G018082P03LogUp_exact q11EdgeS001G018082P03LogY_exact q11EdgeS001G018082P03LogH0_exact q11EdgeS001G018082P03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G018082P03LogDown = N3.frac (870157956611) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G018082P03LogUp = N3.frac (217539489153) (274877906944) := rfl
  have hBridge6 : q11EdgeS001G018082P03LogY = N3.frac (-229353671165) (1969669584387) := rfl
  have hBridge7 : q11EdgeS001G018082P03LogH0 = N3.frac (67982791456279086453069494538830799000206246143924919071720988488693746692663654044492252519834826467452191025385380706641148) (67674415127029809599317972129780338440356330492647259608691510508351701952582506171638260275581382150351223096114398006748373) := rfl
  have hBridge8 : q11EdgeS001G018082P03LogP6 = N3.frac (21186945676243054876583573406935528479265486507274962241225323590267614732151701718873357722219929091323888655320660307044248476806640625) (3409734337173713608329326865577823060632161592926762430612546472845479140331926175719242538515244488633400671673917233218539584297905933779620688881) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (870157956611 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 870157956610 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G018082P03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1969669584387 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1969669584386 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-229353671165 : Int) * 1 < (0 : Int) * 1969669584387 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 229353671164 rfl
  have hBridge16 : q11EdgeS001G018082P03LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G018082P03LogY) = N3.frac (229353671165) (1969669584387) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-229353671165) (1969669584387))
  have hInt18 : (1969669584387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (67674415127029809599317972129780338440356330492647259608691510508351701952582506171638260275581382150351223096114398006748373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (133296237116890110883248373163524088441420853269636942792845899755880339877367281312417594603912113064877313941800761676558769068198452351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-229353671165 : Int) * (67982791456279086453069494538830799000206246143924919071720988488693746692663654044492252519834826467452191025385380706641148 : Int) * (133296237116890110883248373163524088441420853269636942792845899755880339877367281312417594603912113064877313941800761676558769068198452351 : Int) = (-15592102796542205068823907055351762397467514145272805151224732644464615899340986027667798363824339429730868395795002773989309190050097420 : Int) * 1969669584387 * 67674415127029809599317972129780338440356330492647259608691510508351701952582506171638260275581382150351223096114398006748373 := rfl
  have hBridge22 : (q11EdgeS001G018082P03LogY * q11EdgeS001G018082P03LogH0) = N3.frac (-15592102796542205068823907055351762397467514145272805151224732644464615899340986027667798363824339429730868395795002773989309190050097420) (133296237116890110883248373163524088441420853269636942792845899755880339877367281312417594603912113064877313941800761676558769068198452351) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (133296237116890110883248373163524088441420853269636942792845899755880339877367281312417594603912113064877313941800761676558769068198452351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (133296237116890110883248373163524088441420853269636942792845899755880339877367281312417594603912113064877313941800761676558769068198452351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-15592102796542205068823907055351762397467514145272805151224732644464615899340986027667798363824339429730868395795002773989309190050097420 : Int) * (133296237116890110883248373163524088441420853269636942792845899755880339877367281312417594603912113064877313941800761676558769068198452351 : Int) = (-31184205593084410137647814110703524794935028290545610302449465288929231798681972055335596727648678859461736791590005547978618380100194840 : Int) * 1 * 133296237116890110883248373163524088441420853269636942792845899755880339877367281312417594603912113064877313941800761676558769068198452351 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G018082P03LogY * q11EdgeS001G018082P03LogH0)) = N3.frac (-31184205593084410137647814110703524794935028290545610302449465288929231798681972055335596727648678859461736791590005547978618380100194840) (133296237116890110883248373163524088441420853269636942792845899755880339877367281312417594603912113064877313941800761676558769068198452351) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1969669584387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (3409734337173713608329326865577823060632161592926762430612546472845479140331926175719242538515244488633400671673917233218539584297905933779620688881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6716050014771031407139391348746144164439574026225480035634100336997277679609463079756086781635772451990242646582411200341797813347164131782126626318745902100947 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (229353671165 : Int) * (21186945676243054876583573406935528479265486507274962241225323590267614732151701718873357722219929091323888655320660307044248476806640625 : Int) * (6716050014771031407139391348746144164439574026225480035634100336997277679609463079756086781635772451990242646582411200341797813347164131782126626318745902100947 : Int) = (4859303771619768160778998553814929929188948913123286070111784273392955703626830948925645361301443030621116413161488751692494498254062383194580078125 : Int) * 1969669584387 * 3409734337173713608329326865577823060632161592926762430612546472845479140331926175719242538515244488633400671673917233218539584297905933779620688881 := rfl
  have hBridge32 : ((-q11EdgeS001G018082P03LogY) * q11EdgeS001G018082P03LogP6) = N3.frac (4859303771619768160778998553814929929188948913123286070111784273392955703626830948925645361301443030621116413161488751692494498254062383194580078125) (6716050014771031407139391348746144164439574026225480035634100336997277679609463079756086781635772451990242646582411200341797813347164131782126626318745902100947) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1969669584387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1969669584387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3879598271659257314165769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-229353671165 : Int) * (-229353671165 : Int) * (3879598271659257314165769 : Int) = (52603106476862952457225 : Int) * 1969669584387 * 1969669584387 := rfl
  have hBridge37 : (q11EdgeS001G018082P03LogY * q11EdgeS001G018082P03LogY) = N3.frac (52603106476862952457225) (3879598271659257314165769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G018082P03LogY ^ 2) = (q11EdgeS001G018082P03LogY * q11EdgeS001G018082P03LogY) := pow_two q11EdgeS001G018082P03LogY
  have hBridge39 : (q11EdgeS001G018082P03LogY ^ 2) = N3.frac (52603106476862952457225) (3879598271659257314165769) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3879598271659257314165769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3879598271659257314165769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3879598271659257314165769 - (52603106476862952457225 : Int) * 1) * (3879598271659257314165769 : Int) = (3826995165182394361708544 : Int) * 1 * 3879598271659257314165769 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G018082P03LogY ^ 2)) = N3.frac (3826995165182394361708544) (3879598271659257314165769) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (6716050014771031407139391348746144164439574026225480035634100336997277679609463079756086781635772451990242646582411200341797813347164131782126626318745902100947 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3879598271659257314165769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (6624987727056421769786900087070668314018972092561447734525079777890974834816874471335619379031905432303662621910661815438432152042019956522807292511781778358272 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3826995165182394361708544 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (4859303771619768160778998553814929929188948913123286070111784273392955703626830948925645361301443030621116413161488751692494498254062383194580078125 : Int) * 3879598271659257314165769 * (6624987727056421769786900087070668314018972092561447734525079777890974834816874471335619379031905432303662621910661815438432152042019956522807292511781778358272 : Int) = (4859303771619768160778998553814929929188948913123286070111784273392955703626830948925645361301443030621116413161488751692494498254062383194580078125 : Int) * 6716050014771031407139391348746144164439574026225480035634100336997277679609463079756086781635772451990242646582411200341797813347164131782126626318745902100947 * (3826995165182394361708544 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G018082P03LogY) * q11EdgeS001G018082P03LogP6) / ((1 : Rat) - (q11EdgeS001G018082P03LogY ^ 2))) = N3.frac (4859303771619768160778998553814929929188948913123286070111784273392955703626830948925645361301443030621116413161488751692494498254062383194580078125) (6624987727056421769786900087070668314018972092561447734525079777890974834816874471335619379031905432303662621910661815438432152042019956522807292511781778358272) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (6624987727056421769786900087070668314018972092561447734525079777890974834816874471335619379031905432303662621910661815438432152042019956522807292511781778358272 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (3312493863528210884893450043535334157009486046280723867262539888945487417408437235667809689515952716151831310955330907719216076021009978261403646255890889179136 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (4859303771619768160778998553814929929188948913123286070111784273392955703626830948925645361301443030621116413161488751692494498254062383194580078125 : Int) * (3312493863528210884893450043535334157009486046280723867262539888945487417408437235667809689515952716151831310955330907719216076021009978261403646255890889179136 : Int) = (4859303771619768160778998553814929929188948913123286070111784273392955703626830948925645361301443030621116413161488751692494498254062383194580078125 : Int) * 1 * 6624987727056421769786900087070668314018972092561447734525079777890974834816874471335619379031905432303662621910661815438432152042019956522807292511781778358272 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G018082P03LogY) * q11EdgeS001G018082P03LogP6) / ((1 : Rat) - (q11EdgeS001G018082P03LogY ^ 2)))) = N3.frac (4859303771619768160778998553814929929188948913123286070111784273392955703626830948925645361301443030621116413161488751692494498254062383194580078125) (3312493863528210884893450043535334157009486046280723867262539888945487417408437235667809689515952716151831310955330907719216076021009978261403646255890889179136) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS001G018082P03LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS001G018082P03LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS001G018082P03LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G018082P03LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((217539489153 : Int) * 1099511627776 - (870157956611 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS001G018082P03LogUp - q11EdgeS001G018082P03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (870157956611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (870157956611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (870157956611 : Int) = (1 : Int) * 1099511627776 * (870157956611 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G018082P03LogUp - q11EdgeS001G018082P03LogDown) / q11EdgeS001G018082P03LogDown) = N3.frac (1) (870157956611) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (133296237116890110883248373163524088441420853269636942792845899755880339877367281312417594603912113064877313941800761676558769068198452351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (3312493863528210884893450043535334157009486046280723867262539888945487417408437235667809689515952716151831310955330907719216076021009978261403646255890889179136 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (255062027491672238136795653352220730089730425563615737779215571448802531140449667146421346092728359143691010943560479894379637853617768326128080761703598466793472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-31184205593084410137647814110703524794935028290545610302449465288929231798681972055335596727648678859461736791590005547978618380100194840 : Int) * 3312493863528210884893450043535334157009486046280723867262539888945487417408437235667809689515952716151831310955330907719216076021009978261403646255890889179136 - (4859303771619768160778998553814929929188948913123286070111784273392955703626830948925645361301443030621116413161488751692494498254062383194580078125 : Int) * 133296237116890110883248373163524088441420853269636942792845899755880339877367281312417594603912113064877313941800761676558769068198452351) * (255062027491672238136795653352220730089730425563615737779215571448802531140449667146421346092728359143691010943560479894379637853617768326128080761703598466793472 : Int) = (-59670902017768075544511626072552862655149777216412756382971355494965674380563678574306762823026988606553540145747026810957461700477292926528633271169487512372105 : Int) * 133296237116890110883248373163524088441420853269636942792845899755880339877367281312417594603912113064877313941800761676558769068198452351 * 3312493863528210884893450043535334157009486046280723867262539888945487417408437235667809689515952716151831310955330907719216076021009978261403646255890889179136 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G018082P03LogY * q11EdgeS001G018082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS001G018082P03LogY) * q11EdgeS001G018082P03LogP6) / ((1 : Rat) - (q11EdgeS001G018082P03LogY ^ 2))))) = N3.frac (-59670902017768075544511626072552862655149777216412756382971355494965674380563678574306762823026988606553540145747026810957461700477292926528633271169487512372105) (255062027491672238136795653352220730089730425563615737779215571448802531140449667146421346092728359143691010943560479894379637853617768326128080761703598466793472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G018082P03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (255062027491672238136795653352220730089730425563615737779215571448802531140449667146421346092728359143691010943560479894379637853617768326128080761703598466793472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (121623052354656333034894777942762723011841976911361569299323831295396104402756532262049363180507831165166383239536514231862849165734180605949440365649985536000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-59670902017768075544511626072552862655149777216412756382971355494965674380563678574306762823026988606553540145747026810957461700477292926528633271169487512372105 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 255062027491672238136795653352220730089730425563615737779215571448802531140449667146421346092728359143691010943560479894379637853617768326128080761703598466793472) * (121623052354656333034894777942762723011841976911361569299323831295396104402756532262049363180507831165166383239536514231862849165734180605949440365649985536000000000000000000000 : Int) = (140152048315879662972359008879976143036721051049794699068198165056626082642581210804843033293993708062502187717866264990797728553322960135548677350449722160919811960926015356899 : Int) * 255062027491672238136795653352220730089730425563615737779215571448802531140449667146421346092728359143691010943560479894379637853617768326128080761703598466793472 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G018082P03LogY * q11EdgeS001G018082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS001G018082P03LogY) * q11EdgeS001G018082P03LogP6) / ((1 : Rat) - (q11EdgeS001G018082P03LogY ^ 2))))) + ((q11EdgeS001G018082P03LogK : Rat) * L2.lo)) = N3.frac (140152048315879662972359008879976143036721051049794699068198165056626082642581210804843033293993708062502187717866264990797728553322960135548677350449722160919811960926015356899) (121623052354656333034894777942762723011841976911361569299323831295396104402756532262049363180507831165166383239536514231862849165734180605949440365649985536000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (133296237116890110883248373163524088441420853269636942792845899755880339877367281312417594603912113064877313941800761676558769068198452351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3312493863528210884893450043535334157009486046280723867262539888945487417408437235667809689515952716151831310955330907719216076021009978261403646255890889179136 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (85020675830557412712265217784073576696576808521205245926405190482934177046816555715473782030909453047897003647853493298126545951205922775376026920567866155597824 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-31184205593084410137647814110703524794935028290545610302449465288929231798681972055335596727648678859461736791590005547978618380100194840 : Int) * 3312493863528210884893450043535334157009486046280723867262539888945487417408437235667809689515952716151831310955330907719216076021009978261403646255890889179136 + (4859303771619768160778998553814929929188948913123286070111784273392955703626830948925645361301443030621116413161488751692494498254062383194580078125 : Int) * 133296237116890110883248373163524088441420853269636942792845899755880339877367281312417594603912113064877313941800761676558769068198452351) * (85020675830557412712265217784073576696576808521205245926405190482934177046816555715473782030909453047897003647853493298126545951205922775376026920567866155597824 : Int) = (-19890300672339914254560727258597632292620759335772552750116789813389486534153721131982743618964146406971039306343791627776864144238882924599169221385840726780285 : Int) * 133296237116890110883248373163524088441420853269636942792845899755880339877367281312417594603912113064877313941800761676558769068198452351 * 3312493863528210884893450043535334157009486046280723867262539888945487417408437235667809689515952716151831310955330907719216076021009978261403646255890889179136 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G018082P03LogY * q11EdgeS001G018082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS001G018082P03LogY) * q11EdgeS001G018082P03LogP6) / ((1 : Rat) - (q11EdgeS001G018082P03LogY ^ 2))))) = N3.frac (-19890300672339914254560727258597632292620759335772552750116789813389486534153721131982743618964146406971039306343791627776864144238882924599169221385840726780285) (85020675830557412712265217784073576696576808521205245926405190482934177046816555715473782030909453047897003647853493298126545951205922775376026920567866155597824) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (85020675830557412712265217784073576696576808521205245926405190482934177046816555715473782030909453047897003647853493298126545951205922775376026920567866155597824 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (870157956611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (85020675830557412712265217784073576696576808521205245926405190482934177046816555715473782030909453047897003647853493298126545951205922775376026920567866155597824 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-19890300672339914254560727258597632292620759335772552750116789813389486534153721131982743618964146406971039306343791627776864144238882924599169221385840726780285 : Int) * 870157956611 + (1 : Int) * 85020675830557412712265217784073576696576808521205245926405190482934177046816555715473782030909453047897003647853493298126545951205922775376026920567866155597824) * (85020675830557412712265217784073576696576808521205245926405190482934177046816555715473782030909453047897003647853493298126545951205922775376026920567866155597824 : Int) = (-19890300672242207079461522248597527258042405839032010597316276902185015742948310922965116803165999756941166052068053619946274854639103077265634715319006070712701 : Int) * 85020675830557412712265217784073576696576808521205245926405190482934177046816555715473782030909453047897003647853493298126545951205922775376026920567866155597824 * 870157956611 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G018082P03LogY * q11EdgeS001G018082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS001G018082P03LogY) * q11EdgeS001G018082P03LogP6) / ((1 : Rat) - (q11EdgeS001G018082P03LogY ^ 2))))) + ((q11EdgeS001G018082P03LogUp - q11EdgeS001G018082P03LogDown) / q11EdgeS001G018082P03LogDown)) = N3.frac (-19890300672242207079461522248597527258042405839032010597316276902185015742948310922965116803165999756941166052068053619946274854639103077265634715319006070712701) (85020675830557412712265217784073576696576808521205245926405190482934177046816555715473782030909453047897003647853493298126545951205922775376026920567866155597824) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G018082P03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (85020675830557412712265217784073576696576808521205245926405190482934177046816555715473782030909453047897003647853493298126545951205922775376026920567866155597824 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (40541017451552111011631592647587574337280658970453856433107943765132034800918844087349787726835943721722127746512171410620949721911393535316480121883328512000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-19890300672242207079461522248597527258042405839032010597316276902185015742948310922965116803165999756941166052068053619946274854639103077265634715319006070712701 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 85020675830557412712265217784073576696576808521205245926405190482934177046816555715473782030909453047897003647853493298126545951205922775376026920567866155597824) * (40541017451552111011631592647587574337280658970453856433107943765132034800918844087349787726835943721722127746512171410620949721911393535316480121883328512000000000000000000000 : Int) = (46717349438792089028111429782295760103709185386848484482999150575696843638949656224267831553518832766328727826853910450520111273051175617966122341755237669325441305637887661407 : Int) * 85020675830557412712265217784073576696576808521205245926405190482934177046816555715473782030909453047897003647853493298126545951205922775376026920567866155597824 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G018082P03LogY * q11EdgeS001G018082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS001G018082P03LogY) * q11EdgeS001G018082P03LogP6) / ((1 : Rat) - (q11EdgeS001G018082P03LogY ^ 2))))) + ((q11EdgeS001G018082P03LogUp - q11EdgeS001G018082P03LogDown) / q11EdgeS001G018082P03LogDown)) + ((q11EdgeS001G018082P03LogK : Rat) * L2.hi)) = N3.frac (46717349438792089028111429782295760103709185386848484482999150575696843638949656224267831553518832766328727826853910450520111273051175617966122341755237669325441305637887661407) (40541017451552111011631592647587574337280658970453856433107943765132034800918844087349787726835943721722127746512171410620949721911393535316480121883328512000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (121623052354656333034894777942762723011841976911361569299323831295396104402756532262049363180507831165166383239536514231862849165734180605949440365649985536000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1267019728550 : Int) * 121623052354656333034894777942762723011841976911361569299323831295396104402756532262049363180507831165166383239536514231862849165734180605949440365649985536000000000000000000000 ≤ (140152048315879662972359008879976143036721051049794699068198165056626082642581210804843033293993708062502187717866264990797728553322960135548677350449722160919811960926015356899 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 114342253661949121428854894828510559676660258559340470308500275814725323904860997584988221665574457489427767641293271629406039665149389366539400665736409765597653369593081626624 rfl
  have hInt115 : (140152048315879662972359008879976143036721051049794699068198165056626082642581210804843033293993708062502187717866264990797728553322960135548677350449722160919811960926015356899 : Int) * 1099511627776 < ((1267019728550 : Int)+1) * 121623052354656333034894777942762723011841976911361569299323831295396104402756532262049363180507831165166383239536514231862849165734180605949440365649985536000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7280798692707211606039883114252163335181718352021098990823555480670780497895534677061141514933373675738615598243242602456809500584791239410039699913575770402346630406918373375 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G018082P03LogY * q11EdgeS001G018082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS001G018082P03LogY) * q11EdgeS001G018082P03LogP6) / ((1 : Rat) - (q11EdgeS001G018082P03LogY ^ 2))))) + ((q11EdgeS001G018082P03LogK : Rat) * L2.lo))) = N3.frac (1267019728550) 1099511627776 := root129_rdn_cert (1267019728550 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (40541017451552111011631592647587574337280658970453856433107943765132034800918844087349787726835943721722127746512171410620949721911393535316480121883328512000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1267019728556 : Int)-1) * 40541017451552111011631592647587574337280658970453856433107943765132034800918844087349787726835943721722127746512171410620949721911393535316480121883328512000000000000000000000 < (46717349438792089028111429782295760103709185386848484482999150575696843638949656224267831553518832766328727826853910450520111273051175617966122341755237669325441305637887661407 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17416329135621019033994285480260454420758493551706423597968647771880449922038830210718772263997821892524895713717891004669132981905436359394136119636333691460588611836504440831 rfl
  have hInt119 : (46717349438792089028111429782295760103709185386848484482999150575696843638949656224267831553518832766328727826853910450520111273051175617966122341755237669325441305637887661407 : Int) * 1099511627776 ≤ (1267019728556 : Int) * 40541017451552111011631592647587574337280658970453856433107943765132034800918844087349787726835943721722127746512171410620949721911393535316480121883328512000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 23124688315931091977637307167327119916522165418747432835139295993251584878880013876631015462838121829197232032794280405951816740005957175922344002246994820539411388163495559168 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G018082P03LogY * q11EdgeS001G018082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS001G018082P03LogY) * q11EdgeS001G018082P03LogP6) / ((1 : Rat) - (q11EdgeS001G018082P03LogY ^ 2))))) + ((q11EdgeS001G018082P03LogUp - q11EdgeS001G018082P03LogDown) / q11EdgeS001G018082P03LogDown)) + ((q11EdgeS001G018082P03LogK : Rat) * L2.hi))) = N3.frac (1267019728556) 1099511627776 := root129_rup_cert (1267019728556 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G018082P03LogPositive.lo = N3.frac (633509864275) (549755813888) := rfl
  have hBridge122 : q11EdgeS001G018082P03LogPositive.hi = N3.frac (316754932139) (274877906944) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1267019728550 : Int) * 549755813888 = (633509864275 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G018082P03LogY * q11EdgeS001G018082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS001G018082P03LogY) * q11EdgeS001G018082P03LogP6) / ((1 : Rat) - (q11EdgeS001G018082P03LogY ^ 2))))) + ((q11EdgeS001G018082P03LogK : Rat) * L2.lo))) = q11EdgeS001G018082P03LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1267019728556 : Int) * 274877906944 = (316754932139 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G018082P03LogY * q11EdgeS001G018082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS001G018082P03LogY) * q11EdgeS001G018082P03LogP6) / ((1 : Rat) - (q11EdgeS001G018082P03LogY ^ 2))))) + ((q11EdgeS001G018082P03LogUp - q11EdgeS001G018082P03LogDown) / q11EdgeS001G018082P03LogDown)) + ((q11EdgeS001G018082P03LogK : Rat) * L2.hi))) = q11EdgeS001G018082P03LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G018082P03LogValue : QI := ⟨((633509864275 : Rat) / 549755813888), ((316754932139 : Rat) / 274877906944)⟩
theorem q11EdgeS001G018082P03LogValue_exact : logI q11EdgeS001G018082P03LogArgument = q11EdgeS001G018082P03LogValue := by
  refine q11LogI082_exact q11EdgeS001G018082P03LogArgument q11EdgeS001G018082P03LogK q11EdgeS001G018082P03LogPositive q11EdgeS001G018082P03LogValue q11EdgeS001G018082P03LogK_exact q11EdgeS001G018082P03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G018082P03LogArgument = N3.frac (4966238079263323902129875483433111614619601) (1568806121051883219156367938593016001562500) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1568806121051883219156367938593016001562500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1568806121051883219156367938593016001562499 rfl
  have hInt7 : (0 : Int) * 1568806121051883219156367938593016001562500 < (4966238079263323902129875483433111614619601 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4966238079263323902129875483433111614619600 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G018082P03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G018082P03LogPositive.lo = N3.frac (633509864275) (549755813888) := rfl
  have hBridge10 : q11EdgeS001G018082P03LogPositive.hi = N3.frac (316754932139) (274877906944) := rfl
  have hBridge11 : q11EdgeS001G018082P03LogValue.lo = N3.frac (633509864275) (549755813888) := rfl
  have hBridge12 : q11EdgeS001G018082P03LogValue.hi = N3.frac (316754932139) (274877906944) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (633509864275 : Int) * 549755813888 = (633509864275 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS001G018082P03LogPositive.lo = q11EdgeS001G018082P03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (316754932139 : Int) * 274877906944 = (316754932139 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS001G018082P03LogPositive.hi = q11EdgeS001G018082P03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G018082P03AtanMagnitude : Rat := ((2224796566973184710199 : Rat) / 128523596462500000000)
def q11EdgeS001G018082P03AtanReduced : Rat := ((128523596462500000000 : Rat) / 2224796566973184710199)
def q11EdgeS001G018082P03AtanRatio : Rat := ((128523596462500000000 : Rat) / 2224796566973184710199)
def q11EdgeS001G018082P03AtanDown : Rat := ((63517352935 : Rat) / 1099511627776)
def q11EdgeS001G018082P03AtanUp : Rat := ((7939669117 : Rat) / 137438953472)
def q11EdgeS001G018082P03AtanIndex : Nat := 0
theorem q11EdgeS001G018082P03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G018082P03AtanArgument = q11EdgeS001G018082P03AtanMagnitude := by
  have hBridge1 : q11EdgeS001G018082P03AtanArgument = N3.frac (2224796566973184710199) (128523596462500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (128523596462500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 128523596462499999999 rfl
  have hInt5 : (0 : Int) * 128523596462500000000 ≤ (2224796566973184710199 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2224796566973184710199 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G018082P03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G018082P03AtanMagnitude = N3.frac (2224796566973184710199) (128523596462500000000) := rfl
  have hInt8 : (128523596462500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (128523596462500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2224796566973184710199 : Int) * 128523596462500000000 = (2224796566973184710199 : Int) * 128523596462500000000 := rfl
  have hBridge11 : q11EdgeS001G018082P03AtanArgument = q11EdgeS001G018082P03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G018082P03AtanReduced_exact : q11AtanPArg082 q11EdgeS001G018082P03AtanMagnitude = q11EdgeS001G018082P03AtanReduced := by
  have hBridge1 : q11EdgeS001G018082P03AtanMagnitude = N3.frac (2224796566973184710199) (128523596462500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (128523596462500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 128523596462499999999 rfl
  have hInt5 : (1 : Int) * 128523596462500000000 < (2224796566973184710199 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2096272970510684710198 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G018082P03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (128523596462500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2224796566973184710199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2224796566973184710199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 128523596462500000000 * (2224796566973184710199 : Int) = (128523596462500000000 : Int) * 1 * (2224796566973184710199 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G018082P03AtanMagnitude) = N3.frac (128523596462500000000) (2224796566973184710199) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G018082P03AtanReduced = N3.frac (128523596462500000000) (2224796566973184710199) := rfl
  have hInt14 : (2224796566973184710199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2224796566973184710199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (128523596462500000000 : Int) * 2224796566973184710199 = (128523596462500000000 : Int) * 2224796566973184710199 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G018082P03AtanMagnitude) = q11EdgeS001G018082P03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G018082P03AtanIndex_exact : atIdx q11EdgeS001G018082P03AtanReduced = q11EdgeS001G018082P03AtanIndex := by
  have hBridge1 : q11EdgeS001G018082P03AtanReduced = N3.frac (128523596462500000000) (2224796566973184710199) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (2224796566973184710199 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2224796566973184710198 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (128523596462500000000 : Int) * 8 < (1 : Int) * 2224796566973184710199 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1196607795273184710198 rfl
  have hBridge13 : q11EdgeS001G018082P03AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G018082P03AtanIndex]
theorem q11EdgeS001G018082P03AtanRatio_exact : (q11EdgeS001G018082P03AtanReduced - (q11EdgeS001G018082P03AtanIndex : Rat) / 4) / (1 + q11EdgeS001G018082P03AtanReduced * ((q11EdgeS001G018082P03AtanIndex : Rat) / 4)) = q11EdgeS001G018082P03AtanRatio := by
  have hBridge1 : q11EdgeS001G018082P03AtanReduced = N3.frac (128523596462500000000) (2224796566973184710199) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G018082P03AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G018082P03AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G018082P03AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G018082P03AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (2224796566973184710199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2224796566973184710199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((128523596462500000000 : Int) * 1 - (0 : Int) * 2224796566973184710199) * (2224796566973184710199 : Int) = (128523596462500000000 : Int) * 2224796566973184710199 * 1 := rfl
  have hBridge16 : (q11EdgeS001G018082P03AtanReduced - ((q11EdgeS001G018082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (128523596462500000000) (2224796566973184710199) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (2224796566973184710199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (128523596462500000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 2224796566973184710199 * 1 := rfl
  have hBridge22 : (q11EdgeS001G018082P03AtanReduced * ((q11EdgeS001G018082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G018082P03AtanReduced * ((q11EdgeS001G018082P03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2224796566973184710199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2224796566973184710199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (128523596462500000000 : Int) * 1 * (2224796566973184710199 : Int) = (128523596462500000000 : Int) * 2224796566973184710199 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G018082P03AtanReduced - ((q11EdgeS001G018082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G018082P03AtanReduced * ((q11EdgeS001G018082P03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (128523596462500000000) (2224796566973184710199) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G018082P03AtanRatio = N3.frac (128523596462500000000) (2224796566973184710199) := rfl
  have hInt35 : (2224796566973184710199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (2224796566973184710199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (128523596462500000000 : Int) * 2224796566973184710199 = (128523596462500000000 : Int) * 2224796566973184710199 := rfl
  have hBridge38 : ((q11EdgeS001G018082P03AtanReduced - ((q11EdgeS001G018082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G018082P03AtanReduced * ((q11EdgeS001G018082P03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G018082P03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G018082P03AtanDown_exact : rdn q11EdgeS001G018082P03AtanRatio = q11EdgeS001G018082P03AtanDown := by
  have hBridge1 : q11EdgeS001G018082P03AtanRatio = N3.frac (128523596462500000000) (2224796566973184710199) := rfl
  have hInt2 : 0 < (2224796566973184710199 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (63517352935 : Int) * 2224796566973184710199 ≤ (128523596462500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1096992423744422915935 rfl
  have hInt4 : (128523596462500000000 : Int) * 1099511627776 < ((63517352935 : Int)+1) * 2224796566973184710199 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1127804143228761794263 rfl
  have hBridge5 : (rdn q11EdgeS001G018082P03AtanRatio) = N3.frac (63517352935) 1099511627776 := root129_rdn_cert (63517352935 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G018082P03AtanDown = N3.frac (63517352935) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (63517352935 : Int) * 1099511627776 = (63517352935 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G018082P03AtanRatio) = q11EdgeS001G018082P03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G018082P03AtanUp_exact : rup q11EdgeS001G018082P03AtanRatio = q11EdgeS001G018082P03AtanUp := by
  have hBridge1 : q11EdgeS001G018082P03AtanRatio = N3.frac (128523596462500000000) (2224796566973184710199) := rfl
  have hInt2 : 0 < (2224796566973184710199 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((63517352936 : Int)-1) * 2224796566973184710199 < (128523596462500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1096992423744422915934 rfl
  have hInt4 : (128523596462500000000 : Int) * 1099511627776 ≤ (63517352936 : Int) * 2224796566973184710199 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1127804143228761794264 rfl
  have hBridge5 : (rup q11EdgeS001G018082P03AtanRatio) = N3.frac (63517352936) 1099511627776 := root129_rup_cert (63517352936 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G018082P03AtanUp = N3.frac (7939669117) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (63517352936 : Int) * 137438953472 = (7939669117 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G018082P03AtanRatio) = q11EdgeS001G018082P03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G018082P03AtanH0 : Rat := ((1787512489852537421233096288925655123542690358744491224627842477644153139150389064479725787846151658947622989083550087684593 : Rat) / (693 * 2 ^ 400))
def q11EdgeS001G018082P03AtanH1 : Rat := ((492427376961931096115278457153104239541417456809506546434047154435246863508107368487482817673273471 : Rat) / (693 * 2 ^ 320))
def q11EdgeS001G018082P03AtanH2 : Rat := ((1221513872183827457791056373402904366466652693860259800896584011931381175893 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS001G018082P03AtanH3 : Rat := ((144314131142027756972653035192802371111128401416799 : Rat) / (693 * 2 ^ 160))
def q11EdgeS001G018082P03AtanH4 : Rat := ((13261873928646096743739911 : Rat) / (99 * 2 ^ 80))
def q11EdgeS001G018082P03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G018082P03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G018082P03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G018082P03AtanP1 : Rat := ((4034454123869353114225 : Rat) / (1 * 2 ^ 80))
def q11EdgeS001G018082P03AtanP2 : Rat := ((16276820077606429641811657236562705897350625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS001G018082P03AtanP3 : Rat := ((65668083885578744263863609520505510645116689714231414020500140625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS001G018082P03AtanP4 : Rat := ((264934871838771778267623559231920194533712243309298703062716903947658172119394187890625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS001G018082P03AtanP5 : Rat := ((1068867586246731347987693163491154858751745992659329877280880688121750974638180357925335110059954627431640625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS001G018082P03AtanP6 : Rat := ((4312297241203406746960051113305836032577241803230731532687485539579596046877580354011115047687657961791866102005443265644775390625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS001G018082P03AtanH6_exact : hsum (-q11EdgeS001G018082P03AtanDown ^ 2) 6 0 = q11EdgeS001G018082P03AtanH6 := by
  have hBridge1 : q11EdgeS001G018082P03AtanDown = N3.frac (63517352935) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (63517352935 : Int) * (63517352935 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4034454123869353114225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G018082P03AtanDown * q11EdgeS001G018082P03AtanDown) = N3.frac (4034454123869353114225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G018082P03AtanDown ^ 2) = (q11EdgeS001G018082P03AtanDown * q11EdgeS001G018082P03AtanDown) := pow_two q11EdgeS001G018082P03AtanDown
  have hBridge8 : (q11EdgeS001G018082P03AtanDown ^ 2) = N3.frac (4034454123869353114225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G018082P03AtanDown ^ 2)) = N3.frac (-4034454123869353114225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4034454123869353114225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G018082P03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G018082P03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G018082P03AtanH5_exact : hsum (-q11EdgeS001G018082P03AtanDown ^ 2) 5 1 = q11EdgeS001G018082P03AtanH5 := by
  have hBridge1 : q11EdgeS001G018082P03AtanDown = N3.frac (63517352935) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (63517352935 : Int) * (63517352935 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4034454123869353114225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G018082P03AtanDown * q11EdgeS001G018082P03AtanDown) = N3.frac (4034454123869353114225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G018082P03AtanDown ^ 2) = (q11EdgeS001G018082P03AtanDown * q11EdgeS001G018082P03AtanDown) := pow_two q11EdgeS001G018082P03AtanDown
  have hBridge8 : (q11EdgeS001G018082P03AtanDown ^ 2) = N3.frac (4034454123869353114225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G018082P03AtanDown ^ 2)) = N3.frac (-4034454123869353114225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4034454123869353114225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G018082P03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G018082P03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-4034454123869353114225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G018082P03AtanDown ^ 2)) * q11EdgeS001G018082P03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G018082P03AtanDown ^ 2)) * q11EdgeS001G018082P03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G018082P03AtanDown ^ 2)) * q11EdgeS001G018082P03AtanH6)) = q11EdgeS001G018082P03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G018082P03AtanDown ^ 2) 5 0 q11EdgeS001G018082P03AtanH6 q11EdgeS001G018082P03AtanH5 q11EdgeS001G018082P03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_4d44e4e21b177419 : q11EdgeS001G018082P03AtanH4 = N3.frac (13261873928646096743739911) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G018082P03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G018082P03AtanH4_exact : hsum (-q11EdgeS001G018082P03AtanDown ^ 2) 4 2 = q11EdgeS001G018082P03AtanH4 := by
  have hBridge1 : q11EdgeS001G018082P03AtanDown = N3.frac (63517352935) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (63517352935 : Int) * (63517352935 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4034454123869353114225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G018082P03AtanDown * q11EdgeS001G018082P03AtanDown) = N3.frac (4034454123869353114225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G018082P03AtanDown ^ 2) = (q11EdgeS001G018082P03AtanDown * q11EdgeS001G018082P03AtanDown) := pow_two q11EdgeS001G018082P03AtanDown
  have hBridge8 : (q11EdgeS001G018082P03AtanDown ^ 2) = N3.frac (4034454123869353114225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G018082P03AtanDown ^ 2)) = N3.frac (-4034454123869353114225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4034454123869353114225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G018082P03AtanH4 = N3.frac (13261873928646096743739911) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_4d44e4e21b177419
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G018082P03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-4034454123869353114225 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-4034454123869353114225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G018082P03AtanDown ^ 2)) * q11EdgeS001G018082P03AtanH5) = N3.frac (-4034454123869353114225) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-4034454123869353114225 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13261873928646096743739911 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G018082P03AtanDown ^ 2)) * q11EdgeS001G018082P03AtanH5)) = N3.frac (13261873928646096743739911) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13261873928646096743739911 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13261873928646096743739911 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G018082P03AtanDown ^ 2)) * q11EdgeS001G018082P03AtanH5)) = q11EdgeS001G018082P03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G018082P03AtanDown ^ 2) 4 1 q11EdgeS001G018082P03AtanH5 q11EdgeS001G018082P03AtanH4 q11EdgeS001G018082P03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_dba891e2939567d1 : q11EdgeS001G018082P03AtanH3 = N3.frac (144314131142027756972653035192802371111128401416799) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G018082P03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G018082P03AtanH3_exact : hsum (-q11EdgeS001G018082P03AtanDown ^ 2) 3 3 = q11EdgeS001G018082P03AtanH3 := by
  have hBridge1 : q11EdgeS001G018082P03AtanDown = N3.frac (63517352935) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (63517352935 : Int) * (63517352935 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4034454123869353114225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G018082P03AtanDown * q11EdgeS001G018082P03AtanDown) = N3.frac (4034454123869353114225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G018082P03AtanDown ^ 2) = (q11EdgeS001G018082P03AtanDown * q11EdgeS001G018082P03AtanDown) := pow_two q11EdgeS001G018082P03AtanDown
  have hBridge8 : (q11EdgeS001G018082P03AtanDown ^ 2) = N3.frac (4034454123869353114225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G018082P03AtanDown ^ 2)) = N3.frac (-4034454123869353114225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4034454123869353114225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G018082P03AtanH3 = N3.frac (144314131142027756972653035192802371111128401416799) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_dba891e2939567d1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G018082P03AtanH4 = N3.frac (13261873928646096743739911) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_4d44e4e21b177419
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-4034454123869353114225 : Int) * (13261873928646096743739911 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-53504421961661704215966178015663976401274333975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G018082P03AtanDown ^ 2)) * q11EdgeS001G018082P03AtanH4) = N3.frac (-53504421961661704215966178015663976401274333975) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-53504421961661704215966178015663976401274333975 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144314131142027756972653035192802371111128401416799 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G018082P03AtanDown ^ 2)) * q11EdgeS001G018082P03AtanH4)) = N3.frac (144314131142027756972653035192802371111128401416799) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144314131142027756972653035192802371111128401416799 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144314131142027756972653035192802371111128401416799 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G018082P03AtanDown ^ 2)) * q11EdgeS001G018082P03AtanH4)) = q11EdgeS001G018082P03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G018082P03AtanDown ^ 2) 3 2 q11EdgeS001G018082P03AtanH4 q11EdgeS001G018082P03AtanH3 q11EdgeS001G018082P03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_8bddf85cbad8a321 : q11EdgeS001G018082P03AtanH2 = N3.frac (1221513872183827457791056373402904366466652693860259800896584011931381175893) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G018082P03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G018082P03AtanH2_exact : hsum (-q11EdgeS001G018082P03AtanDown ^ 2) 2 4 = q11EdgeS001G018082P03AtanH2 := by
  have hBridge1 : q11EdgeS001G018082P03AtanDown = N3.frac (63517352935) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (63517352935 : Int) * (63517352935 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4034454123869353114225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G018082P03AtanDown * q11EdgeS001G018082P03AtanDown) = N3.frac (4034454123869353114225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G018082P03AtanDown ^ 2) = (q11EdgeS001G018082P03AtanDown * q11EdgeS001G018082P03AtanDown) := pow_two q11EdgeS001G018082P03AtanDown
  have hBridge8 : (q11EdgeS001G018082P03AtanDown ^ 2) = N3.frac (4034454123869353114225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G018082P03AtanDown ^ 2)) = N3.frac (-4034454123869353114225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4034454123869353114225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G018082P03AtanH2 = N3.frac (1221513872183827457791056373402904366466652693860259800896584011931381175893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_8bddf85cbad8a321
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G018082P03AtanH3 = N3.frac (144314131142027756972653035192802371111128401416799) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_dba891e2939567d1
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-4034454123869353114225 : Int) * (144314131142027756972653035192802371111128401416799 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-582228741518576522033758922387633000358729334908827416337817112880865775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G018082P03AtanDown ^ 2)) * q11EdgeS001G018082P03AtanH3) = N3.frac (-582228741518576522033758922387633000358729334908827416337817112880865775) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-582228741518576522033758922387633000358729334908827416337817112880865775 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1221513872183827457791056373402904366466652693860259800896584011931381175893 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G018082P03AtanDown ^ 2)) * q11EdgeS001G018082P03AtanH3)) = N3.frac (1221513872183827457791056373402904366466652693860259800896584011931381175893) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1221513872183827457791056373402904366466652693860259800896584011931381175893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1221513872183827457791056373402904366466652693860259800896584011931381175893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G018082P03AtanDown ^ 2)) * q11EdgeS001G018082P03AtanH3)) = q11EdgeS001G018082P03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G018082P03AtanDown ^ 2) 2 3 q11EdgeS001G018082P03AtanH3 q11EdgeS001G018082P03AtanH2 q11EdgeS001G018082P03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_606f025856b308da : q11EdgeS001G018082P03AtanH1 = N3.frac (492427376961931096115278457153104239541417456809506546434047154435246863508107368487482817673273471) (((693 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G018082P03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G018082P03AtanH1_exact : hsum (-q11EdgeS001G018082P03AtanDown ^ 2) 1 5 = q11EdgeS001G018082P03AtanH1 := by
  have hBridge1 : q11EdgeS001G018082P03AtanDown = N3.frac (63517352935) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (63517352935 : Int) * (63517352935 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4034454123869353114225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G018082P03AtanDown * q11EdgeS001G018082P03AtanDown) = N3.frac (4034454123869353114225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G018082P03AtanDown ^ 2) = (q11EdgeS001G018082P03AtanDown * q11EdgeS001G018082P03AtanDown) := pow_two q11EdgeS001G018082P03AtanDown
  have hBridge8 : (q11EdgeS001G018082P03AtanDown ^ 2) = N3.frac (4034454123869353114225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G018082P03AtanDown ^ 2)) = N3.frac (-4034454123869353114225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4034454123869353114225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G018082P03AtanH1 = N3.frac (492427376961931096115278457153104239541417456809506546434047154435246863508107368487482817673273471) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_606f025856b308da
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G018082P03AtanH2 = N3.frac (1221513872183827457791056373402904366466652693860259800896584011931381175893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_8bddf85cbad8a321
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-4034454123869353114225 : Int) * (1221513872183827457791056373402904366466652693860259800896584011931381175893 : Int) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (-985628335799132917971556972062298931807287854880243423719456971685893147220598567821424409075585 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G018082P03AtanDown ^ 2)) * q11EdgeS001G018082P03AtanH2) = N3.frac (-985628335799132917971556972062298931807287854880243423719456971685893147220598567821424409075585) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 320 : Nat) : Int) + (-985628335799132917971556972062298931807287854880243423719456971685893147220598567821424409075585 : Int) * 3) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (492427376961931096115278457153104239541417456809506546434047154435246863508107368487482817673273471 : Int) * 3 * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G018082P03AtanDown ^ 2)) * q11EdgeS001G018082P03AtanH2)) = N3.frac (492427376961931096115278457153104239541417456809506546434047154435246863508107368487482817673273471) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (492427376961931096115278457153104239541417456809506546434047154435246863508107368487482817673273471 : Int) * ((693 * 2 ^ 320 : Nat) : Int) = (492427376961931096115278457153104239541417456809506546434047154435246863508107368487482817673273471 : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G018082P03AtanDown ^ 2)) * q11EdgeS001G018082P03AtanH2)) = q11EdgeS001G018082P03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G018082P03AtanDown ^ 2) 1 4 q11EdgeS001G018082P03AtanH2 q11EdgeS001G018082P03AtanH1 q11EdgeS001G018082P03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_4355a9e91ab47117 : q11EdgeS001G018082P03AtanH0 = N3.frac (1787512489852537421233096288925655123542690358744491224627842477644153139150389064479725787846151658947622989083550087684593) (((693 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G018082P03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G018082P03AtanH0_exact : hsum (-q11EdgeS001G018082P03AtanDown ^ 2) 0 6 = q11EdgeS001G018082P03AtanH0 := by
  have hBridge1 : q11EdgeS001G018082P03AtanDown = N3.frac (63517352935) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (63517352935 : Int) * (63517352935 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4034454123869353114225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G018082P03AtanDown * q11EdgeS001G018082P03AtanDown) = N3.frac (4034454123869353114225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G018082P03AtanDown ^ 2) = (q11EdgeS001G018082P03AtanDown * q11EdgeS001G018082P03AtanDown) := pow_two q11EdgeS001G018082P03AtanDown
  have hBridge8 : (q11EdgeS001G018082P03AtanDown ^ 2) = N3.frac (4034454123869353114225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G018082P03AtanDown ^ 2)) = N3.frac (-4034454123869353114225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4034454123869353114225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G018082P03AtanH0 = N3.frac (1787512489852537421233096288925655123542690358744491224627842477644153139150389064479725787846151658947622989083550087684593) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_4355a9e91ab47117
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G018082P03AtanH1 = N3.frac (492427376961931096115278457153104239541417456809506546434047154435246863508107368487482817673273471) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_606f025856b308da
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-4034454123869353114225 : Int) * (492427376961931096115278457153104239541417456809506546434047154435246863508107368487482817673273471 : Int) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (-1986675661690231398455697272432105367795755686160669763804456438515662907281883398618441976983858237457909093563925224975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G018082P03AtanDown ^ 2)) * q11EdgeS001G018082P03AtanH1) = N3.frac (-1986675661690231398455697272432105367795755686160669763804456438515662907281883398618441976983858237457909093563925224975) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 400 : Nat) : Int) + (-1986675661690231398455697272432105367795755686160669763804456438515662907281883398618441976983858237457909093563925224975 : Int) * 1) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (1787512489852537421233096288925655123542690358744491224627842477644153139150389064479725787846151658947622989083550087684593 : Int) * 1 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G018082P03AtanDown ^ 2)) * q11EdgeS001G018082P03AtanH1)) = N3.frac (1787512489852537421233096288925655123542690358744491224627842477644153139150389064479725787846151658947622989083550087684593) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1787512489852537421233096288925655123542690358744491224627842477644153139150389064479725787846151658947622989083550087684593 : Int) * ((693 * 2 ^ 400 : Nat) : Int) = (1787512489852537421233096288925655123542690358744491224627842477644153139150389064479725787846151658947622989083550087684593 : Int) * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G018082P03AtanDown ^ 2)) * q11EdgeS001G018082P03AtanH1)) = q11EdgeS001G018082P03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G018082P03AtanDown ^ 2) 0 5 q11EdgeS001G018082P03AtanH1 q11EdgeS001G018082P03AtanH0 q11EdgeS001G018082P03AtanH1_exact hBridge33
theorem q11EdgeS001G018082P03AtanP0_exact : (q11EdgeS001G018082P03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G018082P03AtanP0 := by
  have hBridge1 : q11EdgeS001G018082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G018082P03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_20257247a4bdcaa3 : q11EdgeS001G018082P03AtanP1 = N3.frac (4034454123869353114225) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G018082P03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G018082P03AtanP1_exact : (q11EdgeS001G018082P03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G018082P03AtanP1 := by
  have hBridge1 : q11EdgeS001G018082P03AtanP1 = N3.frac (4034454123869353114225) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_20257247a4bdcaa3
  have hBridge2 : q11EdgeS001G018082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G018082P03AtanDown = N3.frac (63517352935) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (63517352935 : Int) * (63517352935 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4034454123869353114225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G018082P03AtanDown * q11EdgeS001G018082P03AtanDown) = N3.frac (4034454123869353114225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G018082P03AtanDown ^ 2) = (q11EdgeS001G018082P03AtanDown * q11EdgeS001G018082P03AtanDown) := pow_two q11EdgeS001G018082P03AtanDown
  have hBridge10 : (q11EdgeS001G018082P03AtanDown ^ 2) = N3.frac (4034454123869353114225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (4034454123869353114225 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4034454123869353114225 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G018082P03AtanP0 * (q11EdgeS001G018082P03AtanDown ^ 2)) = N3.frac (4034454123869353114225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4034454123869353114225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (4034454123869353114225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G018082P03AtanP0 * (q11EdgeS001G018082P03AtanDown ^ 2)) = q11EdgeS001G018082P03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G018082P03AtanDown ^ 2) 0 q11EdgeS001G018082P03AtanP0 q11EdgeS001G018082P03AtanP1 q11EdgeS001G018082P03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_ecea433556456900 : q11EdgeS001G018082P03AtanP2 = N3.frac (16276820077606429641811657236562705897350625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G018082P03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G018082P03AtanP2_exact : (q11EdgeS001G018082P03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G018082P03AtanP2 := by
  have hBridge1 : q11EdgeS001G018082P03AtanP2 = N3.frac (16276820077606429641811657236562705897350625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_ecea433556456900
  have hBridge2 : q11EdgeS001G018082P03AtanP1 = N3.frac (4034454123869353114225) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_20257247a4bdcaa3
  have hBridge3 : q11EdgeS001G018082P03AtanDown = N3.frac (63517352935) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (63517352935 : Int) * (63517352935 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4034454123869353114225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G018082P03AtanDown * q11EdgeS001G018082P03AtanDown) = N3.frac (4034454123869353114225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G018082P03AtanDown ^ 2) = (q11EdgeS001G018082P03AtanDown * q11EdgeS001G018082P03AtanDown) := pow_two q11EdgeS001G018082P03AtanDown
  have hBridge10 : (q11EdgeS001G018082P03AtanDown ^ 2) = N3.frac (4034454123869353114225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4034454123869353114225 : Int) * (4034454123869353114225 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (16276820077606429641811657236562705897350625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G018082P03AtanP1 * (q11EdgeS001G018082P03AtanDown ^ 2)) = N3.frac (16276820077606429641811657236562705897350625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (16276820077606429641811657236562705897350625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (16276820077606429641811657236562705897350625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G018082P03AtanP1 * (q11EdgeS001G018082P03AtanDown ^ 2)) = q11EdgeS001G018082P03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G018082P03AtanDown ^ 2) 1 q11EdgeS001G018082P03AtanP1 q11EdgeS001G018082P03AtanP2 q11EdgeS001G018082P03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_40adc2ceea2e44aa : q11EdgeS001G018082P03AtanP3 = N3.frac (65668083885578744263863609520505510645116689714231414020500140625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G018082P03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G018082P03AtanP3_exact : (q11EdgeS001G018082P03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G018082P03AtanP3 := by
  have hBridge1 : q11EdgeS001G018082P03AtanP3 = N3.frac (65668083885578744263863609520505510645116689714231414020500140625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_40adc2ceea2e44aa
  have hBridge2 : q11EdgeS001G018082P03AtanP2 = N3.frac (16276820077606429641811657236562705897350625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_ecea433556456900
  have hBridge3 : q11EdgeS001G018082P03AtanDown = N3.frac (63517352935) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (63517352935 : Int) * (63517352935 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4034454123869353114225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G018082P03AtanDown * q11EdgeS001G018082P03AtanDown) = N3.frac (4034454123869353114225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G018082P03AtanDown ^ 2) = (q11EdgeS001G018082P03AtanDown * q11EdgeS001G018082P03AtanDown) := pow_two q11EdgeS001G018082P03AtanDown
  have hBridge10 : (q11EdgeS001G018082P03AtanDown ^ 2) = N3.frac (4034454123869353114225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (16276820077606429641811657236562705897350625 : Int) * (4034454123869353114225 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (65668083885578744263863609520505510645116689714231414020500140625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G018082P03AtanP2 * (q11EdgeS001G018082P03AtanDown ^ 2)) = N3.frac (65668083885578744263863609520505510645116689714231414020500140625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (65668083885578744263863609520505510645116689714231414020500140625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (65668083885578744263863609520505510645116689714231414020500140625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G018082P03AtanP2 * (q11EdgeS001G018082P03AtanDown ^ 2)) = q11EdgeS001G018082P03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G018082P03AtanDown ^ 2) 2 q11EdgeS001G018082P03AtanP2 q11EdgeS001G018082P03AtanP3 q11EdgeS001G018082P03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_ce5cb0df0707d5d9 : q11EdgeS001G018082P03AtanP4 = N3.frac (264934871838771778267623559231920194533712243309298703062716903947658172119394187890625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G018082P03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G018082P03AtanP4_exact : (q11EdgeS001G018082P03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G018082P03AtanP4 := by
  have hBridge1 : q11EdgeS001G018082P03AtanP4 = N3.frac (264934871838771778267623559231920194533712243309298703062716903947658172119394187890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_ce5cb0df0707d5d9
  have hBridge2 : q11EdgeS001G018082P03AtanP3 = N3.frac (65668083885578744263863609520505510645116689714231414020500140625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_40adc2ceea2e44aa
  have hBridge3 : q11EdgeS001G018082P03AtanDown = N3.frac (63517352935) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (63517352935 : Int) * (63517352935 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4034454123869353114225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G018082P03AtanDown * q11EdgeS001G018082P03AtanDown) = N3.frac (4034454123869353114225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G018082P03AtanDown ^ 2) = (q11EdgeS001G018082P03AtanDown * q11EdgeS001G018082P03AtanDown) := pow_two q11EdgeS001G018082P03AtanDown
  have hBridge10 : (q11EdgeS001G018082P03AtanDown ^ 2) = N3.frac (4034454123869353114225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (65668083885578744263863609520505510645116689714231414020500140625 : Int) * (4034454123869353114225 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (264934871838771778267623559231920194533712243309298703062716903947658172119394187890625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G018082P03AtanP3 * (q11EdgeS001G018082P03AtanDown ^ 2)) = N3.frac (264934871838771778267623559231920194533712243309298703062716903947658172119394187890625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (264934871838771778267623559231920194533712243309298703062716903947658172119394187890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (264934871838771778267623559231920194533712243309298703062716903947658172119394187890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G018082P03AtanP3 * (q11EdgeS001G018082P03AtanDown ^ 2)) = q11EdgeS001G018082P03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G018082P03AtanDown ^ 2) 3 q11EdgeS001G018082P03AtanP3 q11EdgeS001G018082P03AtanP4 q11EdgeS001G018082P03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_6840ace933742a6b : q11EdgeS001G018082P03AtanP5 = N3.frac (1068867586246731347987693163491154858751745992659329877280880688121750974638180357925335110059954627431640625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G018082P03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G018082P03AtanP5_exact : (q11EdgeS001G018082P03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G018082P03AtanP5 := by
  have hBridge1 : q11EdgeS001G018082P03AtanP5 = N3.frac (1068867586246731347987693163491154858751745992659329877280880688121750974638180357925335110059954627431640625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_6840ace933742a6b
  have hBridge2 : q11EdgeS001G018082P03AtanP4 = N3.frac (264934871838771778267623559231920194533712243309298703062716903947658172119394187890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_ce5cb0df0707d5d9
  have hBridge3 : q11EdgeS001G018082P03AtanDown = N3.frac (63517352935) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (63517352935 : Int) * (63517352935 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4034454123869353114225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G018082P03AtanDown * q11EdgeS001G018082P03AtanDown) = N3.frac (4034454123869353114225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G018082P03AtanDown ^ 2) = (q11EdgeS001G018082P03AtanDown * q11EdgeS001G018082P03AtanDown) := pow_two q11EdgeS001G018082P03AtanDown
  have hBridge10 : (q11EdgeS001G018082P03AtanDown ^ 2) = N3.frac (4034454123869353114225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (264934871838771778267623559231920194533712243309298703062716903947658172119394187890625 : Int) * (4034454123869353114225 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (1068867586246731347987693163491154858751745992659329877280880688121750974638180357925335110059954627431640625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G018082P03AtanP4 * (q11EdgeS001G018082P03AtanDown ^ 2)) = N3.frac (1068867586246731347987693163491154858751745992659329877280880688121750974638180357925335110059954627431640625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1068867586246731347987693163491154858751745992659329877280880688121750974638180357925335110059954627431640625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (1068867586246731347987693163491154858751745992659329877280880688121750974638180357925335110059954627431640625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G018082P03AtanP4 * (q11EdgeS001G018082P03AtanDown ^ 2)) = q11EdgeS001G018082P03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G018082P03AtanDown ^ 2) 4 q11EdgeS001G018082P03AtanP4 q11EdgeS001G018082P03AtanP5 q11EdgeS001G018082P03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_eadcde9f6af6484c : q11EdgeS001G018082P03AtanP6 = N3.frac (4312297241203406746960051113305836032577241803230731532687485539579596046877580354011115047687657961791866102005443265644775390625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS001G018082P03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G018082P03AtanP6_exact : (q11EdgeS001G018082P03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G018082P03AtanP6 := by
  have hBridge1 : q11EdgeS001G018082P03AtanP6 = N3.frac (4312297241203406746960051113305836032577241803230731532687485539579596046877580354011115047687657961791866102005443265644775390625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_eadcde9f6af6484c
  have hBridge2 : q11EdgeS001G018082P03AtanP5 = N3.frac (1068867586246731347987693163491154858751745992659329877280880688121750974638180357925335110059954627431640625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_6840ace933742a6b
  have hBridge3 : q11EdgeS001G018082P03AtanDown = N3.frac (63517352935) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (63517352935 : Int) * (63517352935 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4034454123869353114225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G018082P03AtanDown * q11EdgeS001G018082P03AtanDown) = N3.frac (4034454123869353114225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G018082P03AtanDown ^ 2) = (q11EdgeS001G018082P03AtanDown * q11EdgeS001G018082P03AtanDown) := pow_two q11EdgeS001G018082P03AtanDown
  have hBridge10 : (q11EdgeS001G018082P03AtanDown ^ 2) = N3.frac (4034454123869353114225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1068867586246731347987693163491154858751745992659329877280880688121750974638180357925335110059954627431640625 : Int) * (4034454123869353114225 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (4312297241203406746960051113305836032577241803230731532687485539579596046877580354011115047687657961791866102005443265644775390625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G018082P03AtanP5 * (q11EdgeS001G018082P03AtanDown ^ 2)) = N3.frac (4312297241203406746960051113305836032577241803230731532687485539579596046877580354011115047687657961791866102005443265644775390625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4312297241203406746960051113305836032577241803230731532687485539579596046877580354011115047687657961791866102005443265644775390625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (4312297241203406746960051113305836032577241803230731532687485539579596046877580354011115047687657961791866102005443265644775390625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G018082P03AtanP5 * (q11EdgeS001G018082P03AtanDown ^ 2)) = q11EdgeS001G018082P03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G018082P03AtanDown ^ 2) 5 q11EdgeS001G018082P03AtanP5 q11EdgeS001G018082P03AtanP6 q11EdgeS001G018082P03AtanP5_exact hBridge19
def q11EdgeS001G018082P03AtanSeries : QI := ⟨((1784368225776415759776822646941651438216281709822720544972943033744830869325387033396428770990420402127488185929124856957578206248428423599570203887967764649165 : Rat) / (9009 * 2 ^ 520)), ((1784368225804539972099927701533212360495709949619445826398283575637007442297740199599409536538233692991072217154032131917682998206730870790793043681324847688499 : Rat) / (9009 * 2 ^ 520))⟩
def q11EdgeS001G018082P03AtanShifted : QI := ⟨((1784368225776415759776822646941651438216281709822720544972943033744830869325387033396428770990420402127488185929124856957578206248428423599570203887967764649165 : Rat) / (9009 * 2 ^ 520)), ((1784368225804539972099927701533212360495709949619445826398283575637007442297740199599409536538233692991072217154032131917682998206730870790793043681324847688499 : Rat) / (9009 * 2 ^ 520))⟩
def q11EdgeS001G018082P03AtanPositive : QI := ⟨((4462103980895981606062578525765606283593250649927475148995322695380127426894666217858508457555053755374328142341710804055301477570827218299522919266812461819829815519915530557 : Rat) / (859165191650390625 * 2 ^ 520)), ((4462103980898663739973493658277875549682223514130359437798546438670041955651326676372005539492451426053183502442619549360799691160649708497311531610417570190572870725469218499 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS001G018082P03AtanValue : QI := ⟨((831830994637 : Rat) / 549755813888), ((415915497319 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_274cbb4c6b2d8289 : q11EdgeS001G018082P03AtanSeries.lo = N3.frac (1784368225776415759776822646941651438216281709822720544972943033744830869325387033396428770990420402127488185929124856957578206248428423599570203887967764649165) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G018082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_fc188013778d6dd9 : q11EdgeS001G018082P03AtanSeries.hi = N3.frac (1784368225804539972099927701533212360495709949619445826398283575637007442297740199599409536538233692991072217154032131917682998206730870790793043681324847688499) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G018082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G018082P03AtanSeries_exact : atser q11EdgeS001G018082P03AtanRatio = q11EdgeS001G018082P03AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G018082P03AtanRatio q11EdgeS001G018082P03AtanDown q11EdgeS001G018082P03AtanUp q11EdgeS001G018082P03AtanH0 q11EdgeS001G018082P03AtanP6 q11EdgeS001G018082P03AtanSeries
    q11EdgeS001G018082P03AtanDown_exact q11EdgeS001G018082P03AtanUp_exact q11EdgeS001G018082P03AtanH0_exact q11EdgeS001G018082P03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G018082P03AtanDown = N3.frac (63517352935) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G018082P03AtanUp = N3.frac (7939669117) (137438953472) := rfl
  have hBridge6 : q11EdgeS001G018082P03AtanH0 = N3.frac (1787512489852537421233096288925655123542690358744491224627842477644153139150389064479725787846151658947622989083550087684593) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_4355a9e91ab47117
  have hBridge7 : q11EdgeS001G018082P03AtanP6 = N3.frac (4312297241203406746960051113305836032577241803230731532687485539579596046877580354011115047687657961791866102005443265644775390625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_eadcde9f6af6484c
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (63517352935 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 63517352935 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G018082P03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (63517352935 : Int) * (1787512489852537421233096288925655123542690358744491224627842477644153139150389064479725787846151658947622989083550087684593 : Int) * (((693 * 2 ^ 440 : Nat) : Int) : Int) = (113538061693684225489757339886529568458152091055795612601697034680108522278603428251123215018644948402911920076939503122212490542830455 : Int) * 1099511627776 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G018082P03AtanDown * q11EdgeS001G018082P03AtanH0) = N3.frac (113538061693684225489757339886529568458152091055795612601697034680108522278603428251123215018644948402911920076939503122212490542830455) (((693 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (63517352935 : Int) * (4312297241203406746960051113305836032577241803230731532687485539579596046877580354011115047687657961791866102005443265644775390625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (273905705830143610471021804909486461876448825264642197999944508075186113634254076084546237396866326402696704213342451195078158825130615234375 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G018082P03AtanDown * q11EdgeS001G018082P03AtanP6) = N3.frac (273905705830143610471021804909486461876448825264642197999944508075186113634254076084546237396866326402696704213342451195078158825130615234375) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (273905705830143610471021804909486461876448825264642197999944508075186113634254076084546237396866326402696704213342451195078158825130615234375 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (273905705830143610471021804909486461876448825264642197999944508075186113634254076084546237396866326402696704213342451195078158825130615234375 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G018082P03AtanDown * q11EdgeS001G018082P03AtanP6) / (13 : Rat)) = N3.frac (273905705830143610471021804909486461876448825264642197999944508075186113634254076084546237396866326402696704213342451195078158825130615234375) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : ((113538061693684225489757339886529568458152091055795612601697034680108522278603428251123215018644948402911920076939503122212490542830455 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (273905705830143610471021804909486461876448825264642197999944508075186113634254076084546237396866326402696704213342451195078158825130615234375 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (1784368225776415759776822646941651438216281709822720544972943033744830869325387033396428770990420402127488185929124856957578206248428423599570203887967764649165 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G018082P03AtanDown * q11EdgeS001G018082P03AtanH0) - ((q11EdgeS001G018082P03AtanDown * q11EdgeS001G018082P03AtanP6) / (13 : Rat))) = N3.frac (1784368225776415759776822646941651438216281709822720544972943033744830869325387033396428770990420402127488185929124856957578206248428423599570203887967764649165) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt37 : ((113538061693684225489757339886529568458152091055795612601697034680108522278603428251123215018644948402911920076939503122212490542830455 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (273905705830143610471021804909486461876448825264642197999944508075186113634254076084546237396866326402696704213342451195078158825130615234375 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (1784368225776416139410130927520695551052503314370956705731014850538917297248475225604382268066569855308573217985853251095210245941065779977898335519000479492915 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G018082P03AtanDown * q11EdgeS001G018082P03AtanH0) + ((q11EdgeS001G018082P03AtanDown * q11EdgeS001G018082P03AtanP6) / (13 : Rat))) = N3.frac (1784368225776416139410130927520695551052503314370956705731014850538917297248475225604382268066569855308573217985853251095210245941065779977898335519000479492915) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((7939669117 : Int) * 1099511627776 - (63517352935 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS001G018082P03AtanUp - q11EdgeS001G018082P03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt47 : ((1784368225776416139410130927520695551052503314370956705731014850538917297248475225604382268066569855308573217985853251095210245941065779977898335519000479492915 : Int) * 1099511627776 + (1 : Int) * ((9009 * 2 ^ 520 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (1784368225804539972099927701533212360495709949619445826398283575637007442297740199599409536538233692991072217154032131917682998206730870790793043681324847688499 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G018082P03AtanDown * q11EdgeS001G018082P03AtanH0) + ((q11EdgeS001G018082P03AtanDown * q11EdgeS001G018082P03AtanP6) / (13 : Rat))) + (q11EdgeS001G018082P03AtanUp - q11EdgeS001G018082P03AtanDown)) = N3.frac (1784368225804539972099927701533212360495709949619445826398283575637007442297740199599409536538233692991072217154032131917682998206730870790793043681324847688499) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G018082P03AtanSeries.lo = N3.frac (1784368225776415759776822646941651438216281709822720544972943033744830869325387033396428770990420402127488185929124856957578206248428423599570203887967764649165) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_274cbb4c6b2d8289
  have hBridge52 : q11EdgeS001G018082P03AtanSeries.hi = N3.frac (1784368225804539972099927701533212360495709949619445826398283575637007442297740199599409536538233692991072217154032131917682998206730870790793043681324847688499) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fc188013778d6dd9
  have hInt53 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt54 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt55 : (1784368225776415759776822646941651438216281709822720544972943033744830869325387033396428770990420402127488185929124856957578206248428423599570203887967764649165 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (1784368225776415759776822646941651438216281709822720544972943033744830869325387033396428770990420402127488185929124856957578206248428423599570203887967764649165 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G018082P03AtanDown * q11EdgeS001G018082P03AtanH0) - ((q11EdgeS001G018082P03AtanDown * q11EdgeS001G018082P03AtanP6) / (13 : Rat))) = q11EdgeS001G018082P03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt58 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt59 : (1784368225804539972099927701533212360495709949619445826398283575637007442297740199599409536538233692991072217154032131917682998206730870790793043681324847688499 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (1784368225804539972099927701533212360495709949619445826398283575637007442297740199599409536538233692991072217154032131917682998206730870790793043681324847688499 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G018082P03AtanDown * q11EdgeS001G018082P03AtanH0) + ((q11EdgeS001G018082P03AtanDown * q11EdgeS001G018082P03AtanP6) / (13 : Rat))) + (q11EdgeS001G018082P03AtanUp - q11EdgeS001G018082P03AtanDown)) = q11EdgeS001G018082P03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_92605812a51fe886 : q11EdgeS001G018082P03AtanShifted.lo = N3.frac (1784368225776415759776822646941651438216281709822720544972943033744830869325387033396428770990420402127488185929124856957578206248428423599570203887967764649165) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G018082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_6f17269467af3653 : q11EdgeS001G018082P03AtanShifted.hi = N3.frac (1784368225804539972099927701533212360495709949619445826398283575637007442297740199599409536538233692991072217154032131917682998206730870790793043681324847688499) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G018082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G018082P03AtanShifted_exact : atanS q11EdgeS001G018082P03AtanReduced = q11EdgeS001G018082P03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G018082P03AtanReduced q11EdgeS001G018082P03AtanRatio q11EdgeS001G018082P03AtanIndex q11EdgeS001G018082P03AtanSeries q11EdgeS001G018082P03AtanShifted
    q11EdgeS001G018082P03AtanIndex_exact q11EdgeS001G018082P03AtanRatio_exact q11EdgeS001G018082P03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G018082P03AtanSeries.lo = N3.frac (1784368225776415759776822646941651438216281709822720544972943033744830869325387033396428770990420402127488185929124856957578206248428423599570203887967764649165) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_274cbb4c6b2d8289
  have hBridge5 : q11EdgeS001G018082P03AtanSeries.hi = N3.frac (1784368225804539972099927701533212360495709949619445826398283575637007442297740199599409536538233692991072217154032131917682998206730870790793043681324847688499) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fc188013778d6dd9
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt8 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt9 : ((0 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) + (1784368225776415759776822646941651438216281709822720544972943033744830869325387033396428770990420402127488185929124856957578206248428423599570203887967764649165 : Int) * 1) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (1784368225776415759776822646941651438216281709822720544972943033744830869325387033396428770990420402127488185929124856957578206248428423599570203887967764649165 : Int) * 1 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G018082P03AtanSeries.lo) = N3.frac (1784368225776415759776822646941651438216281709822720544972943033744830869325387033396428770990420402127488185929124856957578206248428423599570203887967764649165) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt13 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt14 : ((0 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) + (1784368225804539972099927701533212360495709949619445826398283575637007442297740199599409536538233692991072217154032131917682998206730870790793043681324847688499 : Int) * 1) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (1784368225804539972099927701533212360495709949619445826398283575637007442297740199599409536538233692991072217154032131917682998206730870790793043681324847688499 : Int) * 1 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G018082P03AtanSeries.hi) = N3.frac (1784368225804539972099927701533212360495709949619445826398283575637007442297740199599409536538233692991072217154032131917682998206730870790793043681324847688499) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G018082P03AtanShifted.lo = N3.frac (1784368225776415759776822646941651438216281709822720544972943033744830869325387033396428770990420402127488185929124856957578206248428423599570203887967764649165) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_92605812a51fe886
  have hBridge17 : q11EdgeS001G018082P03AtanShifted.hi = N3.frac (1784368225804539972099927701533212360495709949619445826398283575637007442297740199599409536538233692991072217154032131917682998206730870790793043681324847688499) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6f17269467af3653
  have hInt18 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt19 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt20 : (1784368225776415759776822646941651438216281709822720544972943033744830869325387033396428770990420402127488185929124856957578206248428423599570203887967764649165 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (1784368225776415759776822646941651438216281709822720544972943033744830869325387033396428770990420402127488185929124856957578206248428423599570203887967764649165 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G018082P03AtanSeries.lo) = q11EdgeS001G018082P03AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt23 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt24 : (1784368225804539972099927701533212360495709949619445826398283575637007442297740199599409536538233692991072217154032131917682998206730870790793043681324847688499 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (1784368225804539972099927701533212360495709949619445826398283575637007442297740199599409536538233692991072217154032131917682998206730870790793043681324847688499 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G018082P03AtanSeries.hi) = q11EdgeS001G018082P03AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G018082P03AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_696c71cfbe1921d3 : q11EdgeS001G018082P03AtanPositive.lo = N3.frac (4462103980895981606062578525765606283593250649927475148995322695380127426894666217858508457555053755374328142341710804055301477570827218299522919266812461819829815519915530557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G018082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_78ae5904fb3ff928 : q11EdgeS001G018082P03AtanPositive.hi = N3.frac (4462103980898663739973493658277875549682223514130359437798546438670041955651326676372005539492451426053183502442619549360799691160649708497311531610417570190572870725469218499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G018082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G018082P03AtanPositive_exact : atanP q11EdgeS001G018082P03AtanMagnitude = q11EdgeS001G018082P03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G018082P03AtanMagnitude q11EdgeS001G018082P03AtanReduced q11EdgeS001G018082P03AtanShifted q11EdgeS001G018082P03AtanPositive
    q11EdgeS001G018082P03AtanReduced_exact q11EdgeS001G018082P03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G018082P03AtanMagnitude = N3.frac (2224796566973184710199) (128523596462500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (128523596462500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 128523596462499999999 rfl
  have hInt7 : (1 : Int) * 128523596462500000000 < (2224796566973184710199 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2096272970510684710198 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G018082P03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G018082P03AtanShifted.lo = N3.frac (1784368225776415759776822646941651438216281709822720544972943033744830869325387033396428770990420402127488185929124856957578206248428423599570203887967764649165) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_92605812a51fe886
  have hBridge24 : q11EdgeS001G018082P03AtanShifted.hi = N3.frac (1784368225804539972099927701533212360495709949619445826398283575637007442297740199599409536538233692991072217154032131917682998206730870790793043681324847688499) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6f17269467af3653
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) - (1784368225804539972099927701533212360495709949619445826398283575637007442297740199599409536538233692991072217154032131917682998206730870790793043681324847688499 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4462103980895981606062578525765606283593250649927475148995322695380127426894666217858508457555053755374328142341710804055301477570827218299522919266812461819829815519915530557 : Int) * 100000000000000000000 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G018082P03AtanShifted.hi) = N3.frac (4462103980895981606062578525765606283593250649927475148995322695380127426894666217858508457555053755374328142341710804055301477570827218299522919266812461819829815519915530557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) - (1784368225776415759776822646941651438216281709822720544972943033744830869325387033396428770990420402127488185929124856957578206248428423599570203887967764649165 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4462103980898663739973493658277875549682223514130359437798546438670041955651326676372005539492451426053183502442619549360799691160649708497311531610417570190572870725469218499 : Int) * 200000000000000000000 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G018082P03AtanShifted.lo) = N3.frac (4462103980898663739973493658277875549682223514130359437798546438670041955651326676372005539492451426053183502442619549360799691160649708497311531610417570190572870725469218499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G018082P03AtanPositive.lo = N3.frac (4462103980895981606062578525765606283593250649927475148995322695380127426894666217858508457555053755374328142341710804055301477570827218299522919266812461819829815519915530557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_696c71cfbe1921d3
  have hBridge46 : q11EdgeS001G018082P03AtanPositive.hi = N3.frac (4462103980898663739973493658277875549682223514130359437798546438670041955651326676372005539492451426053183502442619549360799691160649708497311531610417570190572870725469218499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_78ae5904fb3ff928
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4462103980895981606062578525765606283593250649927475148995322695380127426894666217858508457555053755374328142341710804055301477570827218299522919266812461819829815519915530557 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4462103980895981606062578525765606283593250649927475148995322695380127426894666217858508457555053755374328142341710804055301477570827218299522919266812461819829815519915530557 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G018082P03AtanShifted.hi) = q11EdgeS001G018082P03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4462103980898663739973493658277875549682223514130359437798546438670041955651326676372005539492451426053183502442619549360799691160649708497311531610417570190572870725469218499 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4462103980898663739973493658277875549682223514130359437798546438670041955651326676372005539492451426053183502442619549360799691160649708497311531610417570190572870725469218499 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G018082P03AtanShifted.lo) = q11EdgeS001G018082P03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G018082P03AtanValue_exact : atanI q11EdgeS001G018082P03AtanArgument = q11EdgeS001G018082P03AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G018082P03AtanArgument q11EdgeS001G018082P03AtanMagnitude q11EdgeS001G018082P03AtanPositive q11EdgeS001G018082P03AtanValue
    q11EdgeS001G018082P03AtanMagnitude_exact q11EdgeS001G018082P03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G018082P03AtanArgument = N3.frac (2224796566973184710199) (128523596462500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (128523596462500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 128523596462499999999 rfl
  have hInt7 : (0 : Int) * 128523596462500000000 ≤ (2224796566973184710199 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2224796566973184710199 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G018082P03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G018082P03AtanPositive.lo = N3.frac (4462103980895981606062578525765606283593250649927475148995322695380127426894666217858508457555053755374328142341710804055301477570827218299522919266812461819829815519915530557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_696c71cfbe1921d3
  have hBridge10 : q11EdgeS001G018082P03AtanPositive.hi = N3.frac (4462103980898663739973493658277875549682223514130359437798546438670041955651326676372005539492451426053183502442619549360799691160649708497311531610417570190572870725469218499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_78ae5904fb3ff928
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1663661989274 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4462103980895981606062578525765606283593250649927475148995322695380127426894666217858508457555053755374328142341710804055301477570827218299522919266812461819829815519915530557 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 356187545031276356774094051813741583737381067391596282380875174885016587920919171396114244684156800968079732663125122986048321346564681438445959735692376000112748749737951232 rfl
  have hInt13 : (4462103980895981606062578525765606283593250649927475148995322695380127426894666217858508457555053755374328142341710804055301477570827218299522919266812461819829815519915530557 : Int) * 1099511627776 < ((1663661989274 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2592810053622357853920788546058242492494591751888600786464622018632790349260052135098223781492250254209154081067393744986155505075623469163297710769576462399887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS001G018082P03AtanPositive.lo) = N3.frac (1663661989274) 1099511627776 := root129_rdn_cert (1663661989274 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1663661989276 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4462103980898663739973493658277875549682223514130359437798546438670041955651326676372005539492451426053183502442619549360799691160649708497311531610417570190572870725469218499 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 356227368681148468435132503045188671111713344320028154561258978514911792649641692115936836046793674803664086614745481819695079188737884310201218095003461305878453218101428223 rfl
  have hInt17 : (4462103980898663739973493658277875549682223514130359437798546438670041955651326676372005539492451426053183502442619549360799691160649708497311531610417570190572870725469218499 : Int) * 1099511627776 ≤ (1663661989276 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2592770229972485742259750094826795405120259474960168914284238215002895144531329614378401190129613380373569727115773386152508747233450266291542452410265377094121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS001G018082P03AtanPositive.hi) = N3.frac (1663661989276) 1099511627776 := root129_rup_cert (1663661989276 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G018082P03AtanValue.lo = N3.frac (831830994637) (549755813888) := rfl
  have hBridge20 : q11EdgeS001G018082P03AtanValue.hi = N3.frac (415915497319) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1663661989274 : Int) * 549755813888 = (831830994637 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G018082P03AtanPositive.lo) = q11EdgeS001G018082P03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1663661989276 : Int) * 274877906944 = (415915497319 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G018082P03AtanPositive.hi) = q11EdgeS001G018082P03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G018082P03 : EV := ⟨⟨((-82128365379 : Rat) / 137438953472), ((-657026923025 : Rat) / 1099511627776)⟩, ⟨((633509864275 : Rat) / 1099511627776), ((316754932139 : Rat) / 549755813888)⟩, ⟨((831830994637 : Rat) / 549755813888), ((415915497319 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS001G018082P03AtU_exact : edge q11EdgeS001G018082P03U q11EdgeS001G018082Y = q11EdgeS001G018082P03 := by
  refine q11Edge082_exact q11EdgeS001G018082P03U q11EdgeS001G018082Y q11EdgeS001G018082P03LogArgument q11EdgeS001G018082P03AtanArgument q11EdgeS001G018082P03LogValue q11EdgeS001G018082P03AtanValue q11EdgeS001G018082P03
    q11EdgeS001G018082P03LogArgument_exact q11EdgeS001G018082P03AtanArgument_exact q11EdgeS001G018082P03LogValue_exact q11EdgeS001G018082P03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G018082P03U = N3.frac (2224796566973184710199) (1252519908445324161250) := rfl
  have hBridge5 : q11EdgeS001G018082Y = N3.frac (102818877170000000) (1002015926756259329) := rfl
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
  have hInt17 : 0 < (1252519908445324161250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1252519908445324161249 rfl
  have hInt18 : (0 : Int) * 1252519908445324161250 ≤ (2224796566973184710199 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2224796566973184710199 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G018082P03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1002015926756259329 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1002015926756259328 rfl
  have hInt22 : (0 : Int) * 1002015926756259329 ≤ (102818877170000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 102818877170000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G018082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G018082P03LogValue.lo = N3.frac (633509864275) (549755813888) := rfl
  have hBridge25 : q11EdgeS001G018082P03LogValue.hi = N3.frac (316754932139) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (633509864275 : Int) * (1099511627776 : Int) = (633509864275 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G018082P03LogValue.lo) = N3.frac (633509864275) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (316754932139 : Int) * (549755813888 : Int) = (316754932139 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G018082P03LogValue.hi) = N3.frac (316754932139) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G018082P03AtanValue.lo = N3.frac (831830994637) (549755813888) := rfl
  have hBridge37 : q11EdgeS001G018082P03AtanValue.hi = N3.frac (415915497319) (274877906944) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((633509864275 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-466001763501 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G018082P03LogValue.lo) - (1 : Rat)) = N3.frac (-466001763501) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1252519908445324161250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1377160203356564858031969402880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (2224796566973184710199 : Int) * (-466001763501 : Int) * (1377160203356564858031969402880000 : Int) = (-1036759123640474728730943620646699 : Int) * 1252519908445324161250 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS001G018082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G018082P03LogValue.lo) - (1 : Rat))) = N3.frac (-1036759123640474728730943620646699) (1377160203356564858031969402880000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1002015926756259329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4303625635489265181349904384 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (102818877170000000 : Int) * (831830994637 : Int) * (4303625635489265181349904384 : Int) = (668186944248286185447578125 : Int) * 1002015926756259329 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS001G018082Y * q11EdgeS001G018082P03AtanValue.lo) = N3.frac (668186944248286185447578125) (4303625635489265181349904384) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1377160203356564858031969402880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4303625635489265181349904384 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (1377160203356564858031969402880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-1036759123640474728730943620646699 : Int) * 4303625635489265181349904384 + (668186944248286185447578125 : Int) * 1377160203356564858031969402880000) * (1377160203356564858031969402880000 : Int) = (-822939301481023149387718620646699 : Int) * 1377160203356564858031969402880000 * 4303625635489265181349904384 := rfl
  have hBridge57 : ((q11EdgeS001G018082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G018082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS001G018082Y * q11EdgeS001G018082P03AtanValue.lo)) = N3.frac (-822939301481023149387718620646699) (1377160203356564858031969402880000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((316754932139 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-233000881749 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G018082P03LogValue.hi) - (1 : Rat)) = N3.frac (-233000881749) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1252519908445324161250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (688580101678282429015984701440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (2224796566973184710199 : Int) * (-233000881749 : Int) * (688580101678282429015984701440000 : Int) = (-518379561816900169515012033258051 : Int) * 1252519908445324161250 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS001G018082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G018082P03LogValue.hi) - (1 : Rat))) = N3.frac (-518379561816900169515012033258051) (688580101678282429015984701440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1002015926756259329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2151812817744632590674952192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (102818877170000000 : Int) * (415915497319 : Int) * (2151812817744632590674952192 : Int) = (334093472124544728962734375 : Int) * 1002015926756259329 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS001G018082Y * q11EdgeS001G018082P03AtanValue.hi) = N3.frac (334093472124544728962734375) (2151812817744632590674952192) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (688580101678282429015984701440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2151812817744632590674952192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (688580101678282429015984701440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-518379561816900169515012033258051 : Int) * 2151812817744632590674952192 + (334093472124544728962734375 : Int) * 688580101678282429015984701440000) * (688580101678282429015984701440000 : Int) = (-411469650737045856246937033258051 : Int) * 688580101678282429015984701440000 * 2151812817744632590674952192 := rfl
  have hBridge77 : ((q11EdgeS001G018082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G018082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS001G018082Y * q11EdgeS001G018082P03AtanValue.hi)) = N3.frac (-411469650737045856246937033258051) (688580101678282429015984701440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1377160203356564858031969402880000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-657026923032 : Int) * 1377160203356564858031969402880000 ≤ (-822939301481023149387718620646699 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1243036472858249531099299841048576 rfl
  have hInt80 : (-822939301481023149387718620646699 : Int) * 1099511627776 < ((-657026923032 : Int)+1) * 1377160203356564858031969402880000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 134123730498315326932669561831423 rfl
  have hBridge81 : (rdn ((q11EdgeS001G018082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G018082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS001G018082Y * q11EdgeS001G018082P03AtanValue.lo))) = N3.frac (-657026923032) 1099511627776 := root129_rdn_cert (-657026923032 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (688580101678282429015984701440000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-657026923025 : Int)-1) * 688580101678282429015984701440000 < (-411469650737045856246937033258051 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 300635357348253704876567690215423 rfl
  have hInt84 : (-411469650737045856246937033258051 : Int) * 1099511627776 ≤ (-657026923025 : Int) * 688580101678282429015984701440000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 387944744330028724139417011224576 rfl
  have hBridge85 : (rup ((q11EdgeS001G018082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G018082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS001G018082Y * q11EdgeS001G018082P03AtanValue.hi))) = N3.frac (-657026923025) 1099511627776 := root129_rup_cert (-657026923025 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G018082P03.g.lo = N3.frac (-82128365379) (137438953472) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-657026923032 : Int) * 137438953472 = (-82128365379 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G018082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G018082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS001G018082Y * q11EdgeS001G018082P03AtanValue.lo))) = q11EdgeS001G018082P03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G018082P03.g.hi = N3.frac (-657026923025) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-657026923025 : Int) * 1099511627776 = (-657026923025 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G018082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G018082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS001G018082Y * q11EdgeS001G018082P03AtanValue.hi))) = q11EdgeS001G018082P03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G018082P03.l.lo = N3.frac (633509864275) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (633509864275 : Int) * 1099511627776 = (633509864275 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G018082P03LogValue.lo) = q11EdgeS001G018082P03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G018082P03.l.hi = N3.frac (316754932139) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (316754932139 : Int) * 549755813888 = (316754932139 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G018082P03LogValue.hi) = q11EdgeS001G018082P03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G018082P03.a.lo = N3.frac (831830994637) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (831830994637 : Int) * 549755813888 = (831830994637 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS001G018082P03AtanValue.lo = q11EdgeS001G018082P03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G018082P03.a.hi = N3.frac (415915497319) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (415915497319 : Int) * 274877906944 = (415915497319 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS001G018082P03AtanValue.hi = q11EdgeS001G018082P03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G018082P03_exact : edge (q11EdgeS001G018082X - pinnedEdge 3) q11EdgeS001G018082Y = q11EdgeS001G018082P03 := by
  rw [q11EdgeS001G018082P03U_exact]
  exact q11EdgeS001G018082P03AtU_exact

end Li2Lean.P0.Q11Data
end
