/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S004G017.Coordinates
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
def q11EdgeS004G017082P03U : Rat := ((130960336859547262359 : Rat) / 88717799458788361250)
def q11EdgeS004G017082P03LogArgument : Rat := ((21490430114884221845332722101851578244881 : Rat) / 7870847940809788444320537918460501562500)
def q11EdgeS004G017082P03AtanArgument : Rat := ((43653445619849087453 : Rat) / 21959104121875000000)
theorem q11EdgeS004G017082P03U_exact : q11EdgeS004G017082X - pinnedEdge 3 = q11EdgeS004G017082P03U := by
  have hBridge1 : q11EdgeS004G017082X = N3.frac (745635846085159952561) (354871197835153445000) := rfl
  have hBridge2 : pinnedEdge 3 = N3.frac (20) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (354871197835153445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (88717799458788361250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((745635846085159952561 : Int) * 32 - (20 : Int) * 354871197835153445000) * (88717799458788361250 : Int) = (130960336859547262359 : Int) * 354871197835153445000 * 32 := rfl
  have hBridge7 : (q11EdgeS004G017082X - pinnedEdge 3) = N3.frac (130960336859547262359) (88717799458788361250) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G017082P03U = N3.frac (130960336859547262359) (88717799458788361250) := rfl
  have hInt9 : (88717799458788361250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (88717799458788361250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (130960336859547262359 : Int) * 88717799458788361250 = (130960336859547262359 : Int) * 88717799458788361250 := rfl
  have hBridge12 : (q11EdgeS004G017082X - pinnedEdge 3) = q11EdgeS004G017082P03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G017082P03LogArgument_exact : q11EdgeS004G017082P03U ^ 2 + q11EdgeS004G017082Y ^ 2 = q11EdgeS004G017082P03LogArgument := by
  have hBridge1 : q11EdgeS004G017082P03U = N3.frac (130960336859547262359) (88717799458788361250) := rfl
  have hInt2 : (88717799458788361250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (88717799458788361250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (7870847940809788444320537918460501562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (130960336859547262359 : Int) * (130960336859547262359 : Int) * (7870847940809788444320537918460501562500 : Int) = (17150609830366093311651081476851578244881 : Int) * 88717799458788361250 * 88717799458788361250 := rfl
  have hBridge6 : (q11EdgeS004G017082P03U * q11EdgeS004G017082P03U) = N3.frac (17150609830366093311651081476851578244881) (7870847940809788444320537918460501562500) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G017082P03U ^ 2) = (q11EdgeS004G017082P03U * q11EdgeS004G017082P03U) := pow_two q11EdgeS004G017082P03U
  have hBridge8 : (q11EdgeS004G017082P03U ^ 2) = N3.frac (17150609830366093311651081476851578244881) (7870847940809788444320537918460501562500) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G017082Y = N3.frac (52701849892500000) (70974239567030689) := rfl
  have hInt10 : (70974239567030689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (70974239567030689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5037342682118264604365144267814721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (52701849892500000 : Int) * (52701849892500000 : Int) * (5037342682118264604365144267814721 : Int) = (2777484982091602261556250000000000 : Int) * 70974239567030689 * 70974239567030689 := rfl
  have hBridge14 : (q11EdgeS004G017082Y * q11EdgeS004G017082Y) = N3.frac (2777484982091602261556250000000000) (5037342682118264604365144267814721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G017082Y ^ 2) = (q11EdgeS004G017082Y * q11EdgeS004G017082Y) := pow_two q11EdgeS004G017082Y
  have hBridge16 : (q11EdgeS004G017082Y ^ 2) = N3.frac (2777484982091602261556250000000000) (5037342682118264604365144267814721) := hBridge15.trans hBridge14
  have hInt17 : (7870847940809788444320537918460501562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5037342682118264604365144267814721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (7870847940809788444320537918460501562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((17150609830366093311651081476851578244881 : Int) * 5037342682118264604365144267814721 + (2777484982091602261556250000000000 : Int) * 7870847940809788444320537918460501562500) * (7870847940809788444320537918460501562500 : Int) = (21490430114884221845332722101851578244881 : Int) * 7870847940809788444320537918460501562500 * 5037342682118264604365144267814721 := rfl
  have hBridge21 : ((q11EdgeS004G017082P03U ^ 2) + (q11EdgeS004G017082Y ^ 2)) = N3.frac (21490430114884221845332722101851578244881) (7870847940809788444320537918460501562500) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G017082P03LogArgument = N3.frac (21490430114884221845332722101851578244881) (7870847940809788444320537918460501562500) := rfl
  have hInt23 : (7870847940809788444320537918460501562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (7870847940809788444320537918460501562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (21490430114884221845332722101851578244881 : Int) * 7870847940809788444320537918460501562500 = (21490430114884221845332722101851578244881 : Int) * 7870847940809788444320537918460501562500 := rfl
  have hBridge26 : ((q11EdgeS004G017082P03U ^ 2) + (q11EdgeS004G017082Y ^ 2)) = q11EdgeS004G017082P03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G017082P03AtanArgument_exact : q11EdgeS004G017082P03U / q11EdgeS004G017082Y = q11EdgeS004G017082P03AtanArgument := by
  have hBridge1 : q11EdgeS004G017082P03U = N3.frac (130960336859547262359) (88717799458788361250) := rfl
  have hBridge2 : q11EdgeS004G017082Y = N3.frac (52701849892500000) (70974239567030689) := rfl
  have hInt3 : (88717799458788361250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (70974239567030689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (21959104121875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (52701849892500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (130960336859547262359 : Int) * 70974239567030689 * (21959104121875000000 : Int) = (43653445619849087453 : Int) * 88717799458788361250 * (52701849892500000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G017082P03U / q11EdgeS004G017082Y) = N3.frac (43653445619849087453) (21959104121875000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G017082P03AtanArgument = N3.frac (43653445619849087453) (21959104121875000000) := rfl
  have hInt10 : (21959104121875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (21959104121875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (43653445619849087453 : Int) * 21959104121875000000 = (43653445619849087453 : Int) * 21959104121875000000 := rfl
  have hBridge13 : (q11EdgeS004G017082P03U / q11EdgeS004G017082Y) = q11EdgeS004G017082P03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G017082P03LogK : Int := 2
def q11EdgeS004G017082P03LogDown : Rat := ((750521988701 : Rat) / 1099511627776)
def q11EdgeS004G017082P03LogUp : Rat := ((375260994351 : Rat) / 549755813888)
def q11EdgeS004G017082P03LogY : Rat := ((-348989639075 : Rat) / 1850033616477)
theorem q11EdgeS004G017082P03LogK_exact : logRed q11EdgeS004G017082P03LogArgument = q11EdgeS004G017082P03LogK := by
  have hBridge1 : q11EdgeS004G017082P03LogArgument = N3.frac (21490430114884221845332722101851578244881) (7870847940809788444320537918460501562500) := rfl
  have hInt2 : (7870847940809788444320537918460501562500 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-313673791013118645414383194805882554979 : Int) * 21490430114884221845332722101851578244881 + (856449614492829564667108297643075221957 : Int) * 7870847940809788444320537918460501562500 = 1 := rfl
  have hBridge4 : q11EdgeS004G017082P03LogArgument.num = (21490430114884221845332722101851578244881 : Int) ∧ q11EdgeS004G017082P03LogArgument.den = (7870847940809788444320537918460501562500 : Nat) := N3.canonical hInt2 (-313673791013118645414383194805882554979) (856449614492829564667108297643075221957) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 133 ≤ 21490430114884221845332722101851578244881 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (21490430114884221845332722101851578244881 : Nat) < 2 ^ (133 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 21490430114884221845332722101851578244881 = 133 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 132 ≤ 7870847940809788444320537918460501562500 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (7870847940809788444320537918460501562500 : Nat) < 2 ^ (132 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 7870847940809788444320537918460501562500 = 132 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (7870847940809788444320537918460501562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (15741695881619576888641075836921003125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (21490430114884221845332722101851578244881 : Int) * 1 * (15741695881619576888641075836921003125000 : Int) = (21490430114884221845332722101851578244881 : Int) * 7870847940809788444320537918460501562500 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS004G017082P03LogArgument / pow2z (1 : Int)) = N3.frac (21490430114884221845332722101851578244881) (15741695881619576888641075836921003125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (15741695881619576888641075836921003125000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15741695881619576888641075836921003124999 rfl
  have hInt41 : (4 : Int) * 15741695881619576888641075836921003125000 < (21490430114884221845332722101851578244881 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1504506818174357981433862957870722234642 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS004G017082P03LogArgument / pow2z (1 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (133 : Int) - 132 = 1 := rfl
  have he : (Nat.log2 q11EdgeS004G017082P03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G017082P03LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 21490430114884221845332722101851578244881 : Int) - (Nat.log2 7870847940809788444320537918460501562500 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS004G017082P03LogArgument (1) he hBridge42
theorem q11EdgeS004G017082P03LogDown_exact : rdn (q11EdgeS004G017082P03LogArgument / pow2z q11EdgeS004G017082P03LogK) = q11EdgeS004G017082P03LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G017082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS004G017082P03LogK]
  have hBridge8 : pow2z q11EdgeS004G017082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G017082P03LogArgument = N3.frac (21490430114884221845332722101851578244881) (7870847940809788444320537918460501562500) := rfl
  have hInt10 : (7870847940809788444320537918460501562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (31483391763239153777282151673842006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (21490430114884221845332722101851578244881 : Int) * 1 * (31483391763239153777282151673842006250000 : Int) = (21490430114884221845332722101851578244881 : Int) * 7870847940809788444320537918460501562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS004G017082P03LogArgument / pow2z q11EdgeS004G017082P03LogK) = N3.frac (21490430114884221845332722101851578244881) (31483391763239153777282151673842006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (31483391763239153777282151673842006250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (750521988701 : Int) * 31483391763239153777282151673842006250000 ≤ (21490430114884221845332722101851578244881 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 23788808546723277479662407562066068164656 rfl
  have hInt18 : (21490430114884221845332722101851578244881 : Int) * 1099511627776 < ((750521988701 : Int)+1) * 31483391763239153777282151673842006250000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7694583216515876297619744111775938085343 rfl
  have hBridge19 : (rdn (q11EdgeS004G017082P03LogArgument / pow2z q11EdgeS004G017082P03LogK)) = N3.frac (750521988701) 1099511627776 := root129_rdn_cert (750521988701 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G017082P03LogDown = N3.frac (750521988701) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (750521988701 : Int) * 1099511627776 = (750521988701 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G017082P03LogArgument / pow2z q11EdgeS004G017082P03LogK)) = q11EdgeS004G017082P03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G017082P03LogUp_exact : rup (q11EdgeS004G017082P03LogArgument / pow2z q11EdgeS004G017082P03LogK) = q11EdgeS004G017082P03LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G017082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS004G017082P03LogK]
  have hBridge8 : pow2z q11EdgeS004G017082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G017082P03LogArgument = N3.frac (21490430114884221845332722101851578244881) (7870847940809788444320537918460501562500) := rfl
  have hInt10 : (7870847940809788444320537918460501562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (31483391763239153777282151673842006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (21490430114884221845332722101851578244881 : Int) * 1 * (31483391763239153777282151673842006250000 : Int) = (21490430114884221845332722101851578244881 : Int) * 7870847940809788444320537918460501562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS004G017082P03LogArgument / pow2z q11EdgeS004G017082P03LogK) = N3.frac (21490430114884221845332722101851578244881) (31483391763239153777282151673842006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (31483391763239153777282151673842006250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((750521988702 : Int)-1) * 31483391763239153777282151673842006250000 < (21490430114884221845332722101851578244881 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23788808546723277479662407562066068164655 rfl
  have hInt18 : (21490430114884221845332722101851578244881 : Int) * 1099511627776 ≤ (750521988702 : Int) * 31483391763239153777282151673842006250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7694583216515876297619744111775938085344 rfl
  have hBridge19 : (rup (q11EdgeS004G017082P03LogArgument / pow2z q11EdgeS004G017082P03LogK)) = N3.frac (750521988702) 1099511627776 := root129_rup_cert (750521988702 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G017082P03LogUp = N3.frac (375260994351) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (750521988702 : Int) * 549755813888 = (375260994351 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G017082P03LogArgument / pow2z q11EdgeS004G017082P03LogK)) = q11EdgeS004G017082P03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G017082P03LogY_exact : logCoordinate q11EdgeS004G017082P03LogDown = q11EdgeS004G017082P03LogY := by
  have hBridge1 : q11EdgeS004G017082P03LogDown = N3.frac (750521988701) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((750521988701 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-348989639075 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS004G017082P03LogDown - (1 : Rat)) = N3.frac (-348989639075) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((750521988701 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1850033616477 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS004G017082P03LogDown + (1 : Rat)) = N3.frac (1850033616477) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1850033616477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1850033616477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-348989639075 : Int) * 1099511627776 * (1850033616477 : Int) = (-348989639075 : Int) * 1099511627776 * (1850033616477 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G017082P03LogDown - (1 : Rat)) / (q11EdgeS004G017082P03LogDown + (1 : Rat))) = N3.frac (-348989639075) (1850033616477) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G017082P03LogDown = ((q11EdgeS004G017082P03LogDown - (1 : Rat)) / (q11EdgeS004G017082P03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G017082P03LogDown = N3.frac (-348989639075) (1850033616477) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G017082P03LogY = N3.frac (-348989639075) (1850033616477) := rfl
  have hInt23 : (1850033616477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1850033616477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-348989639075 : Int) * 1850033616477 = (-348989639075 : Int) * 1850033616477 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G017082P03LogDown = q11EdgeS004G017082P03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G017082P03LogH0 : Rat := ((52818534354051657949139538866867293278639379920167690888563670995532069990188609005843859070060609994948603878095756157836 : Rat) / 52185961534686988311462566378885129191072171082975373380734779349619665719222217087010227069087039782698016502602850340961)
def q11EdgeS004G017082P03LogH1 : Rat := ((5193802842366795531998695232448988877286075852235280120140829006535640981781294414898835454923603 : Rat) / 15247352823082584157626442478788238499389689217993486819045386617439893870071516963863927849486809)
def q11EdgeS004G017082P03LogH2 : Rat := ((4571330003237377242523500985164499243036416126712085417917674004508873696 : Rat) / 22274358972674898692893580179871889413221692315735703773470597749380571605)
def q11EdgeS004G017082P03LogH3 : Rat := ((1338668592141119019343436283550997787525045311149 : Rat) / 9111167069597411982518557779339866624100435300543)
def q11EdgeS004G017082P03LogH4 : Rat := ((43484862083815860478684 : Rat) / 380291598010551947321281)
def q11EdgeS004G017082P03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G017082P03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G017082P03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G017082P03LogP1 : Rat := ((121793768181698766855625 : Rat) / 3422624382094967525891529)
def q11EdgeS004G017082P03LogP2 : Rat := ((14833721967897378945614603366854770049594140625 : Rat) / 11714357660910958263238145716294114230986273957841)
def q11EdgeS004G017082P03LogP3 : Rat := ((1806654894629865808556418347709478156792069282430751776076955322265625 : Rat) / 40093846150814817647208444323769400943799046168324266792247075948885028889)
def q11EdgeS004G017082P03LogP4 : Rat := ((220039307420881288646378569529843901634057466776293212990492004611687857123641284332275390625 : Rat) / 137226175407743257418637982309094146494507202961941381371408479556959044830643652674775350645381281)
def q11EdgeS004G017082P03LogP5 : Rat := ((26799416398880364843077970729018026282308716660725877104917464280544288294733628161612537379135771355533599853515625 : Rat) / 469673653812182894803163097409966162719649539746778360426613014146576991472999953783092043621783358044282148523425653068649)
def q11EdgeS004G017082P03LogP6 : Rat := ((3264001908290051527580171502789875452950694813621292373810757530797632351812883496655755091295097384674475873545562746625006198883056640625 : Rat) / 1607516499165208169275624615194304603872579535110443831086536726030764279834764014494104516416950121590434985381361149817844145584297399678364574321)
theorem q11EdgeS004G017082P03LogH6_exact : hsum (q11EdgeS004G017082P03LogY ^ 2) 6 0 = q11EdgeS004G017082P03LogH6 := by
  have hBridge1 : q11EdgeS004G017082P03LogY = N3.frac (-348989639075) (1850033616477) := rfl
  have hInt2 : (1850033616477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1850033616477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3422624382094967525891529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-348989639075 : Int) * (-348989639075 : Int) * (3422624382094967525891529 : Int) = (121793768181698766855625 : Int) * 1850033616477 * 1850033616477 := rfl
  have hBridge6 : (q11EdgeS004G017082P03LogY * q11EdgeS004G017082P03LogY) = N3.frac (121793768181698766855625) (3422624382094967525891529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G017082P03LogY ^ 2) = (q11EdgeS004G017082P03LogY * q11EdgeS004G017082P03LogY) := pow_two q11EdgeS004G017082P03LogY
  have hBridge8 : (q11EdgeS004G017082P03LogY ^ 2) = N3.frac (121793768181698766855625) (3422624382094967525891529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G017082P03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G017082P03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G017082P03LogH5_exact : hsum (q11EdgeS004G017082P03LogY ^ 2) 5 1 = q11EdgeS004G017082P03LogH5 := by
  have hBridge1 : q11EdgeS004G017082P03LogY = N3.frac (-348989639075) (1850033616477) := rfl
  have hInt2 : (1850033616477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1850033616477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3422624382094967525891529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-348989639075 : Int) * (-348989639075 : Int) * (3422624382094967525891529 : Int) = (121793768181698766855625 : Int) * 1850033616477 * 1850033616477 := rfl
  have hBridge6 : (q11EdgeS004G017082P03LogY * q11EdgeS004G017082P03LogY) = N3.frac (121793768181698766855625) (3422624382094967525891529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G017082P03LogY ^ 2) = (q11EdgeS004G017082P03LogY * q11EdgeS004G017082P03LogY) := pow_two q11EdgeS004G017082P03LogY
  have hBridge8 : (q11EdgeS004G017082P03LogY ^ 2) = N3.frac (121793768181698766855625) (3422624382094967525891529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G017082P03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G017082P03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3422624382094967525891529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (121793768181698766855625 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3422624382094967525891529 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G017082P03LogY ^ 2) * q11EdgeS004G017082P03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G017082P03LogY ^ 2) * q11EdgeS004G017082P03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G017082P03LogY ^ 2) * q11EdgeS004G017082P03LogH6)) = q11EdgeS004G017082P03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G017082P03LogY ^ 2) 5 0 q11EdgeS004G017082P03LogH6 q11EdgeS004G017082P03LogH5 q11EdgeS004G017082P03LogH6_exact hBridge32
theorem q11EdgeS004G017082P03LogH4_exact : hsum (q11EdgeS004G017082P03LogY ^ 2) 4 2 = q11EdgeS004G017082P03LogH4 := by
  have hBridge1 : q11EdgeS004G017082P03LogY = N3.frac (-348989639075) (1850033616477) := rfl
  have hInt2 : (1850033616477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1850033616477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3422624382094967525891529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-348989639075 : Int) * (-348989639075 : Int) * (3422624382094967525891529 : Int) = (121793768181698766855625 : Int) * 1850033616477 * 1850033616477 := rfl
  have hBridge6 : (q11EdgeS004G017082P03LogY * q11EdgeS004G017082P03LogY) = N3.frac (121793768181698766855625) (3422624382094967525891529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G017082P03LogY ^ 2) = (q11EdgeS004G017082P03LogY * q11EdgeS004G017082P03LogY) := pow_two q11EdgeS004G017082P03LogY
  have hBridge8 : (q11EdgeS004G017082P03LogY ^ 2) = N3.frac (121793768181698766855625) (3422624382094967525891529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G017082P03LogH4 = N3.frac (43484862083815860478684) (380291598010551947321281) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G017082P03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3422624382094967525891529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3422624382094967525891529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (121793768181698766855625 : Int) * (1 : Int) * (3422624382094967525891529 : Int) = (11072160743790796986875 : Int) * 3422624382094967525891529 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G017082P03LogY ^ 2) * q11EdgeS004G017082P03LogH5) = N3.frac (11072160743790796986875) (3422624382094967525891529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3422624382094967525891529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (380291598010551947321281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3422624382094967525891529 + (11072160743790796986875 : Int) * 9) * (380291598010551947321281 : Int) = (43484862083815860478684 : Int) * 9 * 3422624382094967525891529 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G017082P03LogY ^ 2) * q11EdgeS004G017082P03LogH5)) = N3.frac (43484862083815860478684) (380291598010551947321281) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (380291598010551947321281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (380291598010551947321281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (43484862083815860478684 : Int) * 380291598010551947321281 = (43484862083815860478684 : Int) * 380291598010551947321281 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G017082P03LogY ^ 2) * q11EdgeS004G017082P03LogH5)) = q11EdgeS004G017082P03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G017082P03LogY ^ 2) 4 1 q11EdgeS004G017082P03LogH5 q11EdgeS004G017082P03LogH4 q11EdgeS004G017082P03LogH5_exact hBridge32
theorem q11EdgeS004G017082P03LogH3_exact : hsum (q11EdgeS004G017082P03LogY ^ 2) 3 3 = q11EdgeS004G017082P03LogH3 := by
  have hBridge1 : q11EdgeS004G017082P03LogY = N3.frac (-348989639075) (1850033616477) := rfl
  have hInt2 : (1850033616477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1850033616477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3422624382094967525891529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-348989639075 : Int) * (-348989639075 : Int) * (3422624382094967525891529 : Int) = (121793768181698766855625 : Int) * 1850033616477 * 1850033616477 := rfl
  have hBridge6 : (q11EdgeS004G017082P03LogY * q11EdgeS004G017082P03LogY) = N3.frac (121793768181698766855625) (3422624382094967525891529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G017082P03LogY ^ 2) = (q11EdgeS004G017082P03LogY * q11EdgeS004G017082P03LogY) := pow_two q11EdgeS004G017082P03LogY
  have hBridge8 : (q11EdgeS004G017082P03LogY ^ 2) = N3.frac (121793768181698766855625) (3422624382094967525891529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G017082P03LogH3 = N3.frac (1338668592141119019343436283550997787525045311149) (9111167069597411982518557779339866624100435300543) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G017082P03LogH4 = N3.frac (43484862083815860478684) (380291598010551947321281) := rfl
  have hInt19 : (3422624382094967525891529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (380291598010551947321281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1301595295656773140359793968477123803442919328649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (121793768181698766855625 : Int) * (43484862083815860478684 : Int) * (1301595295656773140359793968477123803442919328649 : Int) = (5296185212049411283377473581981997726017997500 : Int) * 3422624382094967525891529 * 380291598010551947321281 := rfl
  have hBridge23 : ((q11EdgeS004G017082P03LogY ^ 2) * q11EdgeS004G017082P03LogH4) = N3.frac (5296185212049411283377473581981997726017997500) (1301595295656773140359793968477123803442919328649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1301595295656773140359793968477123803442919328649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (9111167069597411982518557779339866624100435300543 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1301595295656773140359793968477123803442919328649 + (5296185212049411283377473581981997726017997500 : Int) * 7) * (9111167069597411982518557779339866624100435300543 : Int) = (1338668592141119019343436283550997787525045311149 : Int) * 7 * 1301595295656773140359793968477123803442919328649 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G017082P03LogY ^ 2) * q11EdgeS004G017082P03LogH4)) = N3.frac (1338668592141119019343436283550997787525045311149) (9111167069597411982518557779339866624100435300543) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (9111167069597411982518557779339866624100435300543 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9111167069597411982518557779339866624100435300543 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1338668592141119019343436283550997787525045311149 : Int) * 9111167069597411982518557779339866624100435300543 = (1338668592141119019343436283550997787525045311149 : Int) * 9111167069597411982518557779339866624100435300543 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G017082P03LogY ^ 2) * q11EdgeS004G017082P03LogH4)) = q11EdgeS004G017082P03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G017082P03LogY ^ 2) 3 2 q11EdgeS004G017082P03LogH4 q11EdgeS004G017082P03LogH3 q11EdgeS004G017082P03LogH4_exact hBridge32
theorem q11EdgeS004G017082P03LogH2_exact : hsum (q11EdgeS004G017082P03LogY ^ 2) 2 4 = q11EdgeS004G017082P03LogH2 := by
  have hBridge1 : q11EdgeS004G017082P03LogY = N3.frac (-348989639075) (1850033616477) := rfl
  have hInt2 : (1850033616477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1850033616477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3422624382094967525891529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-348989639075 : Int) * (-348989639075 : Int) * (3422624382094967525891529 : Int) = (121793768181698766855625 : Int) * 1850033616477 * 1850033616477 := rfl
  have hBridge6 : (q11EdgeS004G017082P03LogY * q11EdgeS004G017082P03LogY) = N3.frac (121793768181698766855625) (3422624382094967525891529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G017082P03LogY ^ 2) = (q11EdgeS004G017082P03LogY * q11EdgeS004G017082P03LogY) := pow_two q11EdgeS004G017082P03LogY
  have hBridge8 : (q11EdgeS004G017082P03LogY ^ 2) = N3.frac (121793768181698766855625) (3422624382094967525891529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G017082P03LogH2 = N3.frac (4571330003237377242523500985164499243036416126712085417917674004508873696) (22274358972674898692893580179871889413221692315735703773470597749380571605) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G017082P03LogH3 = N3.frac (1338668592141119019343436283550997787525045311149) (9111167069597411982518557779339866624100435300543) := rfl
  have hInt19 : (3422624382094967525891529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (9111167069597411982518557779339866624100435300543 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4454871794534979738578716035974377882644338463147140754694119549876114321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (121793768181698766855625 : Int) * (1338668592141119019343436283550997787525045311149 : Int) * (4454871794534979738578716035974377882644338463147140754694119549876114321 : Int) = (23291641740479500788956989838024272078415532712988932644710890926551875 : Int) * 3422624382094967525891529 * 9111167069597411982518557779339866624100435300543 := rfl
  have hBridge23 : ((q11EdgeS004G017082P03LogY ^ 2) * q11EdgeS004G017082P03LogH3) = N3.frac (23291641740479500788956989838024272078415532712988932644710890926551875) (4454871794534979738578716035974377882644338463147140754694119549876114321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4454871794534979738578716035974377882644338463147140754694119549876114321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (22274358972674898692893580179871889413221692315735703773470597749380571605 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4454871794534979738578716035974377882644338463147140754694119549876114321 + (23291641740479500788956989838024272078415532712988932644710890926551875 : Int) * 5) * (22274358972674898692893580179871889413221692315735703773470597749380571605 : Int) = (4571330003237377242523500985164499243036416126712085417917674004508873696 : Int) * 5 * 4454871794534979738578716035974377882644338463147140754694119549876114321 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G017082P03LogY ^ 2) * q11EdgeS004G017082P03LogH3)) = N3.frac (4571330003237377242523500985164499243036416126712085417917674004508873696) (22274358972674898692893580179871889413221692315735703773470597749380571605) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (22274358972674898692893580179871889413221692315735703773470597749380571605 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (22274358972674898692893580179871889413221692315735703773470597749380571605 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4571330003237377242523500985164499243036416126712085417917674004508873696 : Int) * 22274358972674898692893580179871889413221692315735703773470597749380571605 = (4571330003237377242523500985164499243036416126712085417917674004508873696 : Int) * 22274358972674898692893580179871889413221692315735703773470597749380571605 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G017082P03LogY ^ 2) * q11EdgeS004G017082P03LogH3)) = q11EdgeS004G017082P03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G017082P03LogY ^ 2) 2 3 q11EdgeS004G017082P03LogH3 q11EdgeS004G017082P03LogH2 q11EdgeS004G017082P03LogH3_exact hBridge32
theorem q11EdgeS004G017082P03LogH1_exact : hsum (q11EdgeS004G017082P03LogY ^ 2) 1 5 = q11EdgeS004G017082P03LogH1 := by
  have hBridge1 : q11EdgeS004G017082P03LogY = N3.frac (-348989639075) (1850033616477) := rfl
  have hInt2 : (1850033616477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1850033616477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3422624382094967525891529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-348989639075 : Int) * (-348989639075 : Int) * (3422624382094967525891529 : Int) = (121793768181698766855625 : Int) * 1850033616477 * 1850033616477 := rfl
  have hBridge6 : (q11EdgeS004G017082P03LogY * q11EdgeS004G017082P03LogY) = N3.frac (121793768181698766855625) (3422624382094967525891529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G017082P03LogY ^ 2) = (q11EdgeS004G017082P03LogY * q11EdgeS004G017082P03LogY) := pow_two q11EdgeS004G017082P03LogY
  have hBridge8 : (q11EdgeS004G017082P03LogY ^ 2) = N3.frac (121793768181698766855625) (3422624382094967525891529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G017082P03LogH1 = N3.frac (5193802842366795531998695232448988877286075852235280120140829006535640981781294414898835454923603) (15247352823082584157626442478788238499389689217993486819045386617439893870071516963863927849486809) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G017082P03LogH2 = N3.frac (4571330003237377242523500985164499243036416126712085417917674004508873696) (22274358972674898692893580179871889413221692315735703773470597749380571605) := rfl
  have hInt19 : (3422624382094967525891529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (22274358972674898692893580179871889413221692315735703773470597749380571605 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (15247352823082584157626442478788238499389689217993486819045386617439893870071516963863927849486809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (121793768181698766855625 : Int) * (4571330003237377242523500985164499243036416126712085417917674004508873696 : Int) * (15247352823082584157626442478788238499389689217993486819045386617439893870071516963863927849486809 : Int) = (111351901339267479456547739519576044156179446237451180459033467389009691757455426944192838428000 : Int) * 3422624382094967525891529 * 22274358972674898692893580179871889413221692315735703773470597749380571605 := rfl
  have hBridge23 : ((q11EdgeS004G017082P03LogY ^ 2) * q11EdgeS004G017082P03LogH2) = N3.frac (111351901339267479456547739519576044156179446237451180459033467389009691757455426944192838428000) (15247352823082584157626442478788238499389689217993486819045386617439893870071516963863927849486809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (15247352823082584157626442478788238499389689217993486819045386617439893870071516963863927849486809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (15247352823082584157626442478788238499389689217993486819045386617439893870071516963863927849486809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 15247352823082584157626442478788238499389689217993486819045386617439893870071516963863927849486809 + (111351901339267479456547739519576044156179446237451180459033467389009691757455426944192838428000 : Int) * 3) * (15247352823082584157626442478788238499389689217993486819045386617439893870071516963863927849486809 : Int) = (5193802842366795531998695232448988877286075852235280120140829006535640981781294414898835454923603 : Int) * 3 * 15247352823082584157626442478788238499389689217993486819045386617439893870071516963863927849486809 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G017082P03LogY ^ 2) * q11EdgeS004G017082P03LogH2)) = N3.frac (5193802842366795531998695232448988877286075852235280120140829006535640981781294414898835454923603) (15247352823082584157626442478788238499389689217993486819045386617439893870071516963863927849486809) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (15247352823082584157626442478788238499389689217993486819045386617439893870071516963863927849486809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (15247352823082584157626442478788238499389689217993486819045386617439893870071516963863927849486809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5193802842366795531998695232448988877286075852235280120140829006535640981781294414898835454923603 : Int) * 15247352823082584157626442478788238499389689217993486819045386617439893870071516963863927849486809 = (5193802842366795531998695232448988877286075852235280120140829006535640981781294414898835454923603 : Int) * 15247352823082584157626442478788238499389689217993486819045386617439893870071516963863927849486809 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G017082P03LogY ^ 2) * q11EdgeS004G017082P03LogH2)) = q11EdgeS004G017082P03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G017082P03LogY ^ 2) 1 4 q11EdgeS004G017082P03LogH2 q11EdgeS004G017082P03LogH1 q11EdgeS004G017082P03LogH2_exact hBridge32
theorem q11EdgeS004G017082P03LogH0_exact : hsum (q11EdgeS004G017082P03LogY ^ 2) 0 6 = q11EdgeS004G017082P03LogH0 := by
  have hBridge1 : q11EdgeS004G017082P03LogY = N3.frac (-348989639075) (1850033616477) := rfl
  have hInt2 : (1850033616477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1850033616477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3422624382094967525891529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-348989639075 : Int) * (-348989639075 : Int) * (3422624382094967525891529 : Int) = (121793768181698766855625 : Int) * 1850033616477 * 1850033616477 := rfl
  have hBridge6 : (q11EdgeS004G017082P03LogY * q11EdgeS004G017082P03LogY) = N3.frac (121793768181698766855625) (3422624382094967525891529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G017082P03LogY ^ 2) = (q11EdgeS004G017082P03LogY * q11EdgeS004G017082P03LogY) := pow_two q11EdgeS004G017082P03LogY
  have hBridge8 : (q11EdgeS004G017082P03LogY ^ 2) = N3.frac (121793768181698766855625) (3422624382094967525891529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G017082P03LogH0 = N3.frac (52818534354051657949139538866867293278639379920167690888563670995532069990188609005843859070060609994948603878095756157836) (52185961534686988311462566378885129191072171082975373380734779349619665719222217087010227069087039782698016502602850340961) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G017082P03LogH1 = N3.frac (5193802842366795531998695232448988877286075852235280120140829006535640981781294414898835454923603) (15247352823082584157626442478788238499389689217993486819045386617439893870071516963863927849486809) := rfl
  have hInt19 : (3422624382094967525891529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (15247352823082584157626442478788238499389689217993486819045386617439893870071516963863927849486809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (52185961534686988311462566378885129191072171082975373380734779349619665719222217087010227069087039782698016502602850340961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (121793768181698766855625 : Int) * (5193802842366795531998695232448988877286075852235280120140829006535640981781294414898835454923603 : Int) * (52185961534686988311462566378885129191072171082975373380734779349619665719222217087010227069087039782698016502602850340961 : Int) = (632572819364669637676972487982164087567208837192317507828891645912404270966391918833632000973570212250587375492905816875 : Int) * 3422624382094967525891529 * 15247352823082584157626442478788238499389689217993486819045386617439893870071516963863927849486809 := rfl
  have hBridge23 : ((q11EdgeS004G017082P03LogY ^ 2) * q11EdgeS004G017082P03LogH1) = N3.frac (632572819364669637676972487982164087567208837192317507828891645912404270966391918833632000973570212250587375492905816875) (52185961534686988311462566378885129191072171082975373380734779349619665719222217087010227069087039782698016502602850340961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (52185961534686988311462566378885129191072171082975373380734779349619665719222217087010227069087039782698016502602850340961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (52185961534686988311462566378885129191072171082975373380734779349619665719222217087010227069087039782698016502602850340961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 52185961534686988311462566378885129191072171082975373380734779349619665719222217087010227069087039782698016502602850340961 + (632572819364669637676972487982164087567208837192317507828891645912404270966391918833632000973570212250587375492905816875 : Int) * 1) * (52185961534686988311462566378885129191072171082975373380734779349619665719222217087010227069087039782698016502602850340961 : Int) = (52818534354051657949139538866867293278639379920167690888563670995532069990188609005843859070060609994948603878095756157836 : Int) * 1 * 52185961534686988311462566378885129191072171082975373380734779349619665719222217087010227069087039782698016502602850340961 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G017082P03LogY ^ 2) * q11EdgeS004G017082P03LogH1)) = N3.frac (52818534354051657949139538866867293278639379920167690888563670995532069990188609005843859070060609994948603878095756157836) (52185961534686988311462566378885129191072171082975373380734779349619665719222217087010227069087039782698016502602850340961) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (52185961534686988311462566378885129191072171082975373380734779349619665719222217087010227069087039782698016502602850340961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (52185961534686988311462566378885129191072171082975373380734779349619665719222217087010227069087039782698016502602850340961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (52818534354051657949139538866867293278639379920167690888563670995532069990188609005843859070060609994948603878095756157836 : Int) * 52185961534686988311462566378885129191072171082975373380734779349619665719222217087010227069087039782698016502602850340961 = (52818534354051657949139538866867293278639379920167690888563670995532069990188609005843859070060609994948603878095756157836 : Int) * 52185961534686988311462566378885129191072171082975373380734779349619665719222217087010227069087039782698016502602850340961 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G017082P03LogY ^ 2) * q11EdgeS004G017082P03LogH1)) = q11EdgeS004G017082P03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G017082P03LogY ^ 2) 0 5 q11EdgeS004G017082P03LogH1 q11EdgeS004G017082P03LogH0 q11EdgeS004G017082P03LogH1_exact hBridge32
theorem q11EdgeS004G017082P03LogP0_exact : (q11EdgeS004G017082P03LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G017082P03LogP0 := by
  have hBridge1 : q11EdgeS004G017082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G017082P03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G017082P03LogP1_exact : (q11EdgeS004G017082P03LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G017082P03LogP1 := by
  have hBridge1 : q11EdgeS004G017082P03LogP1 = N3.frac (121793768181698766855625) (3422624382094967525891529) := rfl
  have hBridge2 : q11EdgeS004G017082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G017082P03LogY = N3.frac (-348989639075) (1850033616477) := rfl
  have hInt4 : (1850033616477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1850033616477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3422624382094967525891529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-348989639075 : Int) * (-348989639075 : Int) * (3422624382094967525891529 : Int) = (121793768181698766855625 : Int) * 1850033616477 * 1850033616477 := rfl
  have hBridge8 : (q11EdgeS004G017082P03LogY * q11EdgeS004G017082P03LogY) = N3.frac (121793768181698766855625) (3422624382094967525891529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G017082P03LogY ^ 2) = (q11EdgeS004G017082P03LogY * q11EdgeS004G017082P03LogY) := pow_two q11EdgeS004G017082P03LogY
  have hBridge10 : (q11EdgeS004G017082P03LogY ^ 2) = N3.frac (121793768181698766855625) (3422624382094967525891529) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3422624382094967525891529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3422624382094967525891529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (121793768181698766855625 : Int) * (3422624382094967525891529 : Int) = (121793768181698766855625 : Int) * 1 * 3422624382094967525891529 := rfl
  have hBridge15 : (q11EdgeS004G017082P03LogP0 * (q11EdgeS004G017082P03LogY ^ 2)) = N3.frac (121793768181698766855625) (3422624382094967525891529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3422624382094967525891529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3422624382094967525891529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (121793768181698766855625 : Int) * 3422624382094967525891529 = (121793768181698766855625 : Int) * 3422624382094967525891529 := rfl
  have hBridge19 : (q11EdgeS004G017082P03LogP0 * (q11EdgeS004G017082P03LogY ^ 2)) = q11EdgeS004G017082P03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G017082P03LogY ^ 2) 0 q11EdgeS004G017082P03LogP0 q11EdgeS004G017082P03LogP1 q11EdgeS004G017082P03LogP0_exact hBridge19
theorem q11EdgeS004G017082P03LogP2_exact : (q11EdgeS004G017082P03LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G017082P03LogP2 := by
  have hBridge1 : q11EdgeS004G017082P03LogP2 = N3.frac (14833721967897378945614603366854770049594140625) (11714357660910958263238145716294114230986273957841) := rfl
  have hBridge2 : q11EdgeS004G017082P03LogP1 = N3.frac (121793768181698766855625) (3422624382094967525891529) := rfl
  have hBridge3 : q11EdgeS004G017082P03LogY = N3.frac (-348989639075) (1850033616477) := rfl
  have hInt4 : (1850033616477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1850033616477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3422624382094967525891529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-348989639075 : Int) * (-348989639075 : Int) * (3422624382094967525891529 : Int) = (121793768181698766855625 : Int) * 1850033616477 * 1850033616477 := rfl
  have hBridge8 : (q11EdgeS004G017082P03LogY * q11EdgeS004G017082P03LogY) = N3.frac (121793768181698766855625) (3422624382094967525891529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G017082P03LogY ^ 2) = (q11EdgeS004G017082P03LogY * q11EdgeS004G017082P03LogY) := pow_two q11EdgeS004G017082P03LogY
  have hBridge10 : (q11EdgeS004G017082P03LogY ^ 2) = N3.frac (121793768181698766855625) (3422624382094967525891529) := hBridge9.trans hBridge8
  have hInt11 : (3422624382094967525891529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3422624382094967525891529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11714357660910958263238145716294114230986273957841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (121793768181698766855625 : Int) * (121793768181698766855625 : Int) * (11714357660910958263238145716294114230986273957841 : Int) = (14833721967897378945614603366854770049594140625 : Int) * 3422624382094967525891529 * 3422624382094967525891529 := rfl
  have hBridge15 : (q11EdgeS004G017082P03LogP1 * (q11EdgeS004G017082P03LogY ^ 2)) = N3.frac (14833721967897378945614603366854770049594140625) (11714357660910958263238145716294114230986273957841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11714357660910958263238145716294114230986273957841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11714357660910958263238145716294114230986273957841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (14833721967897378945614603366854770049594140625 : Int) * 11714357660910958263238145716294114230986273957841 = (14833721967897378945614603366854770049594140625 : Int) * 11714357660910958263238145716294114230986273957841 := rfl
  have hBridge19 : (q11EdgeS004G017082P03LogP1 * (q11EdgeS004G017082P03LogY ^ 2)) = q11EdgeS004G017082P03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G017082P03LogY ^ 2) 1 q11EdgeS004G017082P03LogP1 q11EdgeS004G017082P03LogP2 q11EdgeS004G017082P03LogP1_exact hBridge19
theorem q11EdgeS004G017082P03LogP3_exact : (q11EdgeS004G017082P03LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G017082P03LogP3 := by
  have hBridge1 : q11EdgeS004G017082P03LogP3 = N3.frac (1806654894629865808556418347709478156792069282430751776076955322265625) (40093846150814817647208444323769400943799046168324266792247075948885028889) := rfl
  have hBridge2 : q11EdgeS004G017082P03LogP2 = N3.frac (14833721967897378945614603366854770049594140625) (11714357660910958263238145716294114230986273957841) := rfl
  have hBridge3 : q11EdgeS004G017082P03LogY = N3.frac (-348989639075) (1850033616477) := rfl
  have hInt4 : (1850033616477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1850033616477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3422624382094967525891529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-348989639075 : Int) * (-348989639075 : Int) * (3422624382094967525891529 : Int) = (121793768181698766855625 : Int) * 1850033616477 * 1850033616477 := rfl
  have hBridge8 : (q11EdgeS004G017082P03LogY * q11EdgeS004G017082P03LogY) = N3.frac (121793768181698766855625) (3422624382094967525891529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G017082P03LogY ^ 2) = (q11EdgeS004G017082P03LogY * q11EdgeS004G017082P03LogY) := pow_two q11EdgeS004G017082P03LogY
  have hBridge10 : (q11EdgeS004G017082P03LogY ^ 2) = N3.frac (121793768181698766855625) (3422624382094967525891529) := hBridge9.trans hBridge8
  have hInt11 : (11714357660910958263238145716294114230986273957841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3422624382094967525891529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (40093846150814817647208444323769400943799046168324266792247075948885028889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14833721967897378945614603366854770049594140625 : Int) * (121793768181698766855625 : Int) * (40093846150814817647208444323769400943799046168324266792247075948885028889 : Int) = (1806654894629865808556418347709478156792069282430751776076955322265625 : Int) * 11714357660910958263238145716294114230986273957841 * 3422624382094967525891529 := rfl
  have hBridge15 : (q11EdgeS004G017082P03LogP2 * (q11EdgeS004G017082P03LogY ^ 2)) = N3.frac (1806654894629865808556418347709478156792069282430751776076955322265625) (40093846150814817647208444323769400943799046168324266792247075948885028889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (40093846150814817647208444323769400943799046168324266792247075948885028889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (40093846150814817647208444323769400943799046168324266792247075948885028889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1806654894629865808556418347709478156792069282430751776076955322265625 : Int) * 40093846150814817647208444323769400943799046168324266792247075948885028889 = (1806654894629865808556418347709478156792069282430751776076955322265625 : Int) * 40093846150814817647208444323769400943799046168324266792247075948885028889 := rfl
  have hBridge19 : (q11EdgeS004G017082P03LogP2 * (q11EdgeS004G017082P03LogY ^ 2)) = q11EdgeS004G017082P03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G017082P03LogY ^ 2) 2 q11EdgeS004G017082P03LogP2 q11EdgeS004G017082P03LogP3 q11EdgeS004G017082P03LogP2_exact hBridge19
theorem q11EdgeS004G017082P03LogP4_exact : (q11EdgeS004G017082P03LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G017082P03LogP4 := by
  have hBridge1 : q11EdgeS004G017082P03LogP4 = N3.frac (220039307420881288646378569529843901634057466776293212990492004611687857123641284332275390625) (137226175407743257418637982309094146494507202961941381371408479556959044830643652674775350645381281) := rfl
  have hBridge2 : q11EdgeS004G017082P03LogP3 = N3.frac (1806654894629865808556418347709478156792069282430751776076955322265625) (40093846150814817647208444323769400943799046168324266792247075948885028889) := rfl
  have hBridge3 : q11EdgeS004G017082P03LogY = N3.frac (-348989639075) (1850033616477) := rfl
  have hInt4 : (1850033616477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1850033616477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3422624382094967525891529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-348989639075 : Int) * (-348989639075 : Int) * (3422624382094967525891529 : Int) = (121793768181698766855625 : Int) * 1850033616477 * 1850033616477 := rfl
  have hBridge8 : (q11EdgeS004G017082P03LogY * q11EdgeS004G017082P03LogY) = N3.frac (121793768181698766855625) (3422624382094967525891529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G017082P03LogY ^ 2) = (q11EdgeS004G017082P03LogY * q11EdgeS004G017082P03LogY) := pow_two q11EdgeS004G017082P03LogY
  have hBridge10 : (q11EdgeS004G017082P03LogY ^ 2) = N3.frac (121793768181698766855625) (3422624382094967525891529) := hBridge9.trans hBridge8
  have hInt11 : (40093846150814817647208444323769400943799046168324266792247075948885028889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3422624382094967525891529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (137226175407743257418637982309094146494507202961941381371408479556959044830643652674775350645381281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1806654894629865808556418347709478156792069282430751776076955322265625 : Int) * (121793768181698766855625 : Int) * (137226175407743257418637982309094146494507202961941381371408479556959044830643652674775350645381281 : Int) = (220039307420881288646378569529843901634057466776293212990492004611687857123641284332275390625 : Int) * 40093846150814817647208444323769400943799046168324266792247075948885028889 * 3422624382094967525891529 := rfl
  have hBridge15 : (q11EdgeS004G017082P03LogP3 * (q11EdgeS004G017082P03LogY ^ 2)) = N3.frac (220039307420881288646378569529843901634057466776293212990492004611687857123641284332275390625) (137226175407743257418637982309094146494507202961941381371408479556959044830643652674775350645381281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (137226175407743257418637982309094146494507202961941381371408479556959044830643652674775350645381281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (137226175407743257418637982309094146494507202961941381371408479556959044830643652674775350645381281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (220039307420881288646378569529843901634057466776293212990492004611687857123641284332275390625 : Int) * 137226175407743257418637982309094146494507202961941381371408479556959044830643652674775350645381281 = (220039307420881288646378569529843901634057466776293212990492004611687857123641284332275390625 : Int) * 137226175407743257418637982309094146494507202961941381371408479556959044830643652674775350645381281 := rfl
  have hBridge19 : (q11EdgeS004G017082P03LogP3 * (q11EdgeS004G017082P03LogY ^ 2)) = q11EdgeS004G017082P03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G017082P03LogY ^ 2) 3 q11EdgeS004G017082P03LogP3 q11EdgeS004G017082P03LogP4 q11EdgeS004G017082P03LogP3_exact hBridge19
theorem q11EdgeS004G017082P03LogP5_exact : (q11EdgeS004G017082P03LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G017082P03LogP5 := by
  have hBridge1 : q11EdgeS004G017082P03LogP5 = N3.frac (26799416398880364843077970729018026282308716660725877104917464280544288294733628161612537379135771355533599853515625) (469673653812182894803163097409966162719649539746778360426613014146576991472999953783092043621783358044282148523425653068649) := rfl
  have hBridge2 : q11EdgeS004G017082P03LogP4 = N3.frac (220039307420881288646378569529843901634057466776293212990492004611687857123641284332275390625) (137226175407743257418637982309094146494507202961941381371408479556959044830643652674775350645381281) := rfl
  have hBridge3 : q11EdgeS004G017082P03LogY = N3.frac (-348989639075) (1850033616477) := rfl
  have hInt4 : (1850033616477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1850033616477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3422624382094967525891529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-348989639075 : Int) * (-348989639075 : Int) * (3422624382094967525891529 : Int) = (121793768181698766855625 : Int) * 1850033616477 * 1850033616477 := rfl
  have hBridge8 : (q11EdgeS004G017082P03LogY * q11EdgeS004G017082P03LogY) = N3.frac (121793768181698766855625) (3422624382094967525891529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G017082P03LogY ^ 2) = (q11EdgeS004G017082P03LogY * q11EdgeS004G017082P03LogY) := pow_two q11EdgeS004G017082P03LogY
  have hBridge10 : (q11EdgeS004G017082P03LogY ^ 2) = N3.frac (121793768181698766855625) (3422624382094967525891529) := hBridge9.trans hBridge8
  have hInt11 : (137226175407743257418637982309094146494507202961941381371408479556959044830643652674775350645381281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3422624382094967525891529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (469673653812182894803163097409966162719649539746778360426613014146576991472999953783092043621783358044282148523425653068649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (220039307420881288646378569529843901634057466776293212990492004611687857123641284332275390625 : Int) * (121793768181698766855625 : Int) * (469673653812182894803163097409966162719649539746778360426613014146576991472999953783092043621783358044282148523425653068649 : Int) = (26799416398880364843077970729018026282308716660725877104917464280544288294733628161612537379135771355533599853515625 : Int) * 137226175407743257418637982309094146494507202961941381371408479556959044830643652674775350645381281 * 3422624382094967525891529 := rfl
  have hBridge15 : (q11EdgeS004G017082P03LogP4 * (q11EdgeS004G017082P03LogY ^ 2)) = N3.frac (26799416398880364843077970729018026282308716660725877104917464280544288294733628161612537379135771355533599853515625) (469673653812182894803163097409966162719649539746778360426613014146576991472999953783092043621783358044282148523425653068649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (469673653812182894803163097409966162719649539746778360426613014146576991472999953783092043621783358044282148523425653068649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (469673653812182894803163097409966162719649539746778360426613014146576991472999953783092043621783358044282148523425653068649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (26799416398880364843077970729018026282308716660725877104917464280544288294733628161612537379135771355533599853515625 : Int) * 469673653812182894803163097409966162719649539746778360426613014146576991472999953783092043621783358044282148523425653068649 = (26799416398880364843077970729018026282308716660725877104917464280544288294733628161612537379135771355533599853515625 : Int) * 469673653812182894803163097409966162719649539746778360426613014146576991472999953783092043621783358044282148523425653068649 := rfl
  have hBridge19 : (q11EdgeS004G017082P03LogP4 * (q11EdgeS004G017082P03LogY ^ 2)) = q11EdgeS004G017082P03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G017082P03LogY ^ 2) 4 q11EdgeS004G017082P03LogP4 q11EdgeS004G017082P03LogP5 q11EdgeS004G017082P03LogP4_exact hBridge19
theorem q11EdgeS004G017082P03LogP6_exact : (q11EdgeS004G017082P03LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G017082P03LogP6 := by
  have hBridge1 : q11EdgeS004G017082P03LogP6 = N3.frac (3264001908290051527580171502789875452950694813621292373810757530797632351812883496655755091295097384674475873545562746625006198883056640625) (1607516499165208169275624615194304603872579535110443831086536726030764279834764014494104516416950121590434985381361149817844145584297399678364574321) := rfl
  have hBridge2 : q11EdgeS004G017082P03LogP5 = N3.frac (26799416398880364843077970729018026282308716660725877104917464280544288294733628161612537379135771355533599853515625) (469673653812182894803163097409966162719649539746778360426613014146576991472999953783092043621783358044282148523425653068649) := rfl
  have hBridge3 : q11EdgeS004G017082P03LogY = N3.frac (-348989639075) (1850033616477) := rfl
  have hInt4 : (1850033616477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1850033616477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3422624382094967525891529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-348989639075 : Int) * (-348989639075 : Int) * (3422624382094967525891529 : Int) = (121793768181698766855625 : Int) * 1850033616477 * 1850033616477 := rfl
  have hBridge8 : (q11EdgeS004G017082P03LogY * q11EdgeS004G017082P03LogY) = N3.frac (121793768181698766855625) (3422624382094967525891529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G017082P03LogY ^ 2) = (q11EdgeS004G017082P03LogY * q11EdgeS004G017082P03LogY) := pow_two q11EdgeS004G017082P03LogY
  have hBridge10 : (q11EdgeS004G017082P03LogY ^ 2) = N3.frac (121793768181698766855625) (3422624382094967525891529) := hBridge9.trans hBridge8
  have hInt11 : (469673653812182894803163097409966162719649539746778360426613014146576991472999953783092043621783358044282148523425653068649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3422624382094967525891529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1607516499165208169275624615194304603872579535110443831086536726030764279834764014494104516416950121590434985381361149817844145584297399678364574321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (26799416398880364843077970729018026282308716660725877104917464280544288294733628161612537379135771355533599853515625 : Int) * (121793768181698766855625 : Int) * (1607516499165208169275624615194304603872579535110443831086536726030764279834764014494104516416950121590434985381361149817844145584297399678364574321 : Int) = (3264001908290051527580171502789875452950694813621292373810757530797632351812883496655755091295097384674475873545562746625006198883056640625 : Int) * 469673653812182894803163097409966162719649539746778360426613014146576991472999953783092043621783358044282148523425653068649 * 3422624382094967525891529 := rfl
  have hBridge15 : (q11EdgeS004G017082P03LogP5 * (q11EdgeS004G017082P03LogY ^ 2)) = N3.frac (3264001908290051527580171502789875452950694813621292373810757530797632351812883496655755091295097384674475873545562746625006198883056640625) (1607516499165208169275624615194304603872579535110443831086536726030764279834764014494104516416950121590434985381361149817844145584297399678364574321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1607516499165208169275624615194304603872579535110443831086536726030764279834764014494104516416950121590434985381361149817844145584297399678364574321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1607516499165208169275624615194304603872579535110443831086536726030764279834764014494104516416950121590434985381361149817844145584297399678364574321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3264001908290051527580171502789875452950694813621292373810757530797632351812883496655755091295097384674475873545562746625006198883056640625 : Int) * 1607516499165208169275624615194304603872579535110443831086536726030764279834764014494104516416950121590434985381361149817844145584297399678364574321 = (3264001908290051527580171502789875452950694813621292373810757530797632351812883496655755091295097384674475873545562746625006198883056640625 : Int) * 1607516499165208169275624615194304603872579535110443831086536726030764279834764014494104516416950121590434985381361149817844145584297399678364574321 := rfl
  have hBridge19 : (q11EdgeS004G017082P03LogP5 * (q11EdgeS004G017082P03LogY ^ 2)) = q11EdgeS004G017082P03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G017082P03LogY ^ 2) 5 q11EdgeS004G017082P03LogP5 q11EdgeS004G017082P03LogP6 q11EdgeS004G017082P03LogP5_exact hBridge19
def q11EdgeS004G017082P03LogPositive : QI := ⟨((1104395575209 : Rat) / 1099511627776), ((1104395576959 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G017082P03LogPositive_exact : logPos q11EdgeS004G017082P03LogArgument q11EdgeS004G017082P03LogK = q11EdgeS004G017082P03LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G017082P03LogArgument q11EdgeS004G017082P03LogK q11EdgeS004G017082P03LogDown q11EdgeS004G017082P03LogUp q11EdgeS004G017082P03LogY q11EdgeS004G017082P03LogH0 q11EdgeS004G017082P03LogP6 q11EdgeS004G017082P03LogPositive
    q11EdgeS004G017082P03LogDown_exact q11EdgeS004G017082P03LogUp_exact q11EdgeS004G017082P03LogY_exact q11EdgeS004G017082P03LogH0_exact q11EdgeS004G017082P03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G017082P03LogDown = N3.frac (750521988701) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G017082P03LogUp = N3.frac (375260994351) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G017082P03LogY = N3.frac (-348989639075) (1850033616477) := rfl
  have hBridge7 : q11EdgeS004G017082P03LogH0 = N3.frac (52818534354051657949139538866867293278639379920167690888563670995532069990188609005843859070060609994948603878095756157836) (52185961534686988311462566378885129191072171082975373380734779349619665719222217087010227069087039782698016502602850340961) := rfl
  have hBridge8 : q11EdgeS004G017082P03LogP6 = N3.frac (3264001908290051527580171502789875452950694813621292373810757530797632351812883496655755091295097384674475873545562746625006198883056640625) (1607516499165208169275624615194304603872579535110443831086536726030764279834764014494104516416950121590434985381361149817844145584297399678364574321) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (750521988701 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 750521988700 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G017082P03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1850033616477 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1850033616476 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-348989639075 : Int) * 1 < (0 : Int) * 1850033616477 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 348989639074 rfl
  have hBridge16 : q11EdgeS004G017082P03LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G017082P03LogY) = N3.frac (348989639075) (1850033616477) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-348989639075) (1850033616477))
  have hInt18 : (1850033616477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (52185961534686988311462566378885129191072171082975373380734779349619665719222217087010227069087039782698016502602850340961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (96545783147346582066050519351136525768714610209748991661090161679749488145012499533087514564108056339875183682684978499936471357614397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-348989639075 : Int) * (52818534354051657949139538866867293278639379920167690888563670995532069990188609005843859070060609994948603878095756157836 : Int) * (96545783147346582066050519351136525768714610209748991661090161679749488145012499533087514564108056339875183682684978499936471357614397 : Int) = (-18433121240690976371575562375959951157234530605421124756676001585887783043463561448125742942665617420511450840591783239812394373041700 : Int) * 1850033616477 * 52185961534686988311462566378885129191072171082975373380734779349619665719222217087010227069087039782698016502602850340961 := rfl
  have hBridge22 : (q11EdgeS004G017082P03LogY * q11EdgeS004G017082P03LogH0) = N3.frac (-18433121240690976371575562375959951157234530605421124756676001585887783043463561448125742942665617420511450840591783239812394373041700) (96545783147346582066050519351136525768714610209748991661090161679749488145012499533087514564108056339875183682684978499936471357614397) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (96545783147346582066050519351136525768714610209748991661090161679749488145012499533087514564108056339875183682684978499936471357614397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (96545783147346582066050519351136525768714610209748991661090161679749488145012499533087514564108056339875183682684978499936471357614397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-18433121240690976371575562375959951157234530605421124756676001585887783043463561448125742942665617420511450840591783239812394373041700 : Int) * (96545783147346582066050519351136525768714610209748991661090161679749488145012499533087514564108056339875183682684978499936471357614397 : Int) = (-36866242481381952743151124751919902314469061210842249513352003171775566086927122896251485885331234841022901681183566479624788746083400 : Int) * 1 * 96545783147346582066050519351136525768714610209748991661090161679749488145012499533087514564108056339875183682684978499936471357614397 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G017082P03LogY * q11EdgeS004G017082P03LogH0)) = N3.frac (-36866242481381952743151124751919902314469061210842249513352003171775566086927122896251485885331234841022901681183566479624788746083400) (96545783147346582066050519351136525768714610209748991661090161679749488145012499533087514564108056339875183682684978499936471357614397) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1850033616477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1607516499165208169275624615194304603872579535110443831086536726030764279834764014494104516416950121590434985381361149817844145584297399678364574321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2973959562497056420899528204251000830355519216635193798437600455603774186183018913722387024102469451468477315016624195026333214442859808590071910043960276687117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (348989639075 : Int) * (3264001908290051527580171502789875452950694813621292373810757530797632351812883496655755091295097384674475873545562746625006198883056640625 : Int) * (2973959562497056420899528204251000830355519216635193798437600455603774186183018913722387024102469451468477315016624195026333214442859808590071910043960276687117 : Int) = (1139102847914256333023356460885238989889465126776169219271266253025403911323721633432915938832669710594521771473461283512426587717835605144500732421875 : Int) * 1850033616477 * 1607516499165208169275624615194304603872579535110443831086536726030764279834764014494104516416950121590434985381361149817844145584297399678364574321 := rfl
  have hBridge32 : ((-q11EdgeS004G017082P03LogY) * q11EdgeS004G017082P03LogP6) = N3.frac (1139102847914256333023356460885238989889465126776169219271266253025403911323721633432915938832669710594521771473461283512426587717835605144500732421875) (2973959562497056420899528204251000830355519216635193798437600455603774186183018913722387024102469451468477315016624195026333214442859808590071910043960276687117) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1850033616477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1850033616477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3422624382094967525891529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-348989639075 : Int) * (-348989639075 : Int) * (3422624382094967525891529 : Int) = (121793768181698766855625 : Int) * 1850033616477 * 1850033616477 := rfl
  have hBridge37 : (q11EdgeS004G017082P03LogY * q11EdgeS004G017082P03LogY) = N3.frac (121793768181698766855625) (3422624382094967525891529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G017082P03LogY ^ 2) = (q11EdgeS004G017082P03LogY * q11EdgeS004G017082P03LogY) := pow_two q11EdgeS004G017082P03LogY
  have hBridge39 : (q11EdgeS004G017082P03LogY ^ 2) = N3.frac (121793768181698766855625) (3422624382094967525891529) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3422624382094967525891529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3422624382094967525891529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3422624382094967525891529 - (121793768181698766855625 : Int) * 1) * (3422624382094967525891529 : Int) = (3300830613913268759035904 : Int) * 1 * 3422624382094967525891529 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G017082P03LogY ^ 2)) = N3.frac (3300830613913268759035904) (3422624382094967525891529) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (2973959562497056420899528204251000830355519216635193798437600455603774186183018913722387024102469451468477315016624195026333214442859808590071910043960276687117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3422624382094967525891529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (2868131489912940018326967443009306575093085649142654874700908225757893408830006140244445798325485994487638932194208537455020857189397508597241630547123992788992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3300830613913268759035904 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1139102847914256333023356460885238989889465126776169219271266253025403911323721633432915938832669710594521771473461283512426587717835605144500732421875 : Int) * 3422624382094967525891529 * (2868131489912940018326967443009306575093085649142654874700908225757893408830006140244445798325485994487638932194208537455020857189397508597241630547123992788992 : Int) = (1139102847914256333023356460885238989889465126776169219271266253025403911323721633432915938832669710594521771473461283512426587717835605144500732421875 : Int) * 2973959562497056420899528204251000830355519216635193798437600455603774186183018913722387024102469451468477315016624195026333214442859808590071910043960276687117 * (3300830613913268759035904 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G017082P03LogY) * q11EdgeS004G017082P03LogP6) / ((1 : Rat) - (q11EdgeS004G017082P03LogY ^ 2))) = N3.frac (1139102847914256333023356460885238989889465126776169219271266253025403911323721633432915938832669710594521771473461283512426587717835605144500732421875) (2868131489912940018326967443009306575093085649142654874700908225757893408830006140244445798325485994487638932194208537455020857189397508597241630547123992788992) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (2868131489912940018326967443009306575093085649142654874700908225757893408830006140244445798325485994487638932194208537455020857189397508597241630547123992788992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1434065744956470009163483721504653287546542824571327437350454112878946704415003070122222899162742997243819466097104268727510428594698754298620815273561996394496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (1139102847914256333023356460885238989889465126776169219271266253025403911323721633432915938832669710594521771473461283512426587717835605144500732421875 : Int) * (1434065744956470009163483721504653287546542824571327437350454112878946704415003070122222899162742997243819466097104268727510428594698754298620815273561996394496 : Int) = (1139102847914256333023356460885238989889465126776169219271266253025403911323721633432915938832669710594521771473461283512426587717835605144500732421875 : Int) * 1 * 2868131489912940018326967443009306575093085649142654874700908225757893408830006140244445798325485994487638932194208537455020857189397508597241630547123992788992 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G017082P03LogY) * q11EdgeS004G017082P03LogP6) / ((1 : Rat) - (q11EdgeS004G017082P03LogY ^ 2)))) = N3.frac (1139102847914256333023356460885238989889465126776169219271266253025403911323721633432915938832669710594521771473461283512426587717835605144500732421875) (1434065744956470009163483721504653287546542824571327437350454112878946704415003070122222899162742997243819466097104268727510428594698754298620815273561996394496) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS004G017082P03LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS004G017082P03LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS004G017082P03LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G017082P03LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((375260994351 : Int) * 1099511627776 - (750521988701 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS004G017082P03LogUp - q11EdgeS004G017082P03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (750521988701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (750521988701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (750521988701 : Int) = (1 : Int) * 1099511627776 * (750521988701 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G017082P03LogUp - q11EdgeS004G017082P03LogDown) / q11EdgeS004G017082P03LogDown) = N3.frac (1) (750521988701) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (96545783147346582066050519351136525768714610209748991661090161679749488145012499533087514564108056339875183682684978499936471357614397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1434065744956470009163483721504653287546542824571327437350454112878946704415003070122222899162742997243819466097104268727510428594698754298620815273561996394496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (1434065744956470009163483721504653287546542824571327437350454112878946704415003070122222899162742997243819466097104268727510428594698754298620815273561996394496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-36866242481381952743151124751919902314469061210842249513352003171775566086927122896251485885331234841022901681183566479624788746083400 : Int) * 1434065744956470009163483721504653287546542824571327437350454112878946704415003070122222899162742997243819466097104268727510428594698754298620815273561996394496 - (1139102847914256333023356460885238989889465126776169219271266253025403911323721633432915938832669710594521771473461283512426587717835605144500732421875 : Int) * 96545783147346582066050519351136525768714610209748991661090161679749488145012499533087514564108056339875183682684978499936471357614397) * (1434065744956470009163483721504653287546542824571327437350454112878946704415003070122222899162742997243819466097104268727510428594698754298620815273561996394496 : Int) = (-547601499250332236481460746728229209134485390444532315478512479477417121468710574174286530530173305661115019293465903502644199546721104973851910740880635193075 : Int) * 96545783147346582066050519351136525768714610209748991661090161679749488145012499533087514564108056339875183682684978499936471357614397 * 1434065744956470009163483721504653287546542824571327437350454112878946704415003070122222899162742997243819466097104268727510428594698754298620815273561996394496 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G017082P03LogY * q11EdgeS004G017082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS004G017082P03LogY) * q11EdgeS004G017082P03LogP6) / ((1 : Rat) - (q11EdgeS004G017082P03LogY ^ 2))))) = N3.frac (-547601499250332236481460746728229209134485390444532315478512479477417121468710574174286530530173305661115019293465903502644199546721104973851910740880635193075) (1434065744956470009163483721504653287546542824571327437350454112878946704415003070122222899162742997243819466097104268727510428594698754298620815273561996394496) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G017082P03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (1434065744956470009163483721504653287546542824571327437350454112878946704415003070122222899162742997243819466097104268727510428594698754298620815273561996394496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (683815834501490597326032505752874988339682972226775854754664474906419136245252165852652978497859476682576878593971380580668653771733643674192817341595648000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-547601499250332236481460746728229209134485390444532315478512479477417121468710574174286530530173305661115019293465903502644199546721104973851910740880635193075 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 1434065744956470009163483721504653287546542824571327437350454112878946704415003070122222899162742997243819466097104268727510428594698754298620815273561996394496) * (683815834501490597326032505752874988339682972226775854754664474906419136245252165852652978497859476682576878593971380580668653771733643674192817341595648000000000000000000000 : Int) = (686853292683609655999644979143017670010507892874850615511008064857823123648318956115845801065050188115376132524224231164688809726699443630436724746108818039120713703277875057 : Int) * 1434065744956470009163483721504653287546542824571327437350454112878946704415003070122222899162742997243819466097104268727510428594698754298620815273561996394496 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G017082P03LogY * q11EdgeS004G017082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS004G017082P03LogY) * q11EdgeS004G017082P03LogP6) / ((1 : Rat) - (q11EdgeS004G017082P03LogY ^ 2))))) + ((q11EdgeS004G017082P03LogK : Rat) * L2.lo)) = N3.frac (686853292683609655999644979143017670010507892874850615511008064857823123648318956115845801065050188115376132524224231164688809726699443630436724746108818039120713703277875057) (683815834501490597326032505752874988339682972226775854754664474906419136245252165852652978497859476682576878593971380580668653771733643674192817341595648000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (96545783147346582066050519351136525768714610209748991661090161679749488145012499533087514564108056339875183682684978499936471357614397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1434065744956470009163483721504653287546542824571327437350454112878946704415003070122222899162742997243819466097104268727510428594698754298620815273561996394496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (1434065744956470009163483721504653287546542824571327437350454112878946704415003070122222899162742997243819466097104268727510428594698754298620815273561996394496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-36866242481381952743151124751919902314469061210842249513352003171775566086927122896251485885331234841022901681183566479624788746083400 : Int) * 1434065744956470009163483721504653287546542824571327437350454112878946704415003070122222899162742997243819466097104268727510428594698754298620815273561996394496 + (1139102847914256333023356460885238989889465126776169219271266253025403911323721633432915938832669710594521771473461283512426587717835605144500732421875 : Int) * 96545783147346582066050519351136525768714610209748991661090161679749488145012499533087514564108056339875183682684978499936471357614397) * (1434065744956470009163483721504653287546542824571327437350454112878946704415003070122222899162742997243819466097104268727510428594698754298620815273561996394496 : Int) = (-547601496972126540652948080681516287364007410665602061926174040934884615417902751526843263664341427995775598104422360555721632521867929538180700451879170349325 : Int) * 96545783147346582066050519351136525768714610209748991661090161679749488145012499533087514564108056339875183682684978499936471357614397 * 1434065744956470009163483721504653287546542824571327437350454112878946704415003070122222899162742997243819466097104268727510428594698754298620815273561996394496 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G017082P03LogY * q11EdgeS004G017082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS004G017082P03LogY) * q11EdgeS004G017082P03LogP6) / ((1 : Rat) - (q11EdgeS004G017082P03LogY ^ 2))))) = N3.frac (-547601496972126540652948080681516287364007410665602061926174040934884615417902751526843263664341427995775598104422360555721632521867929538180700451879170349325) (1434065744956470009163483721504653287546542824571327437350454112878946704415003070122222899162742997243819466097104268727510428594698754298620815273561996394496) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (1434065744956470009163483721504653287546542824571327437350454112878946704415003070122222899162742997243819466097104268727510428594698754298620815273561996394496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (750521988701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (1434065744956470009163483721504653287546542824571327437350454112878946704415003070122222899162742997243819466097104268727510428594698754298620815273561996394496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-547601496972126540652948080681516287364007410665602061926174040934884615417902751526843263664341427995775598104422360555721632521867929538180700451879170349325 : Int) * 750521988701 + (1 : Int) * 1434065744956470009163483721504653287546542824571327437350454112878946704415003070122222899162742997243819466097104268727510428594698754298620815273561996394496) * (1434065744956470009163483721504653287546542824571327437350454112878946704415003070122222899162742997243819466097104268727510428594698754298620815273561996394496 : Int) = (-547601496970215782851649621201268170201781481107857824052369580607982737329661144720571204518586581119805596094049750317384545332287532716150696739242321910029 : Int) * 1434065744956470009163483721504653287546542824571327437350454112878946704415003070122222899162742997243819466097104268727510428594698754298620815273561996394496 * 750521988701 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G017082P03LogY * q11EdgeS004G017082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS004G017082P03LogY) * q11EdgeS004G017082P03LogP6) / ((1 : Rat) - (q11EdgeS004G017082P03LogY ^ 2))))) + ((q11EdgeS004G017082P03LogUp - q11EdgeS004G017082P03LogDown) / q11EdgeS004G017082P03LogDown)) = N3.frac (-547601496970215782851649621201268170201781481107857824052369580607982737329661144720571204518586581119805596094049750317384545332287532716150696739242321910029) (1434065744956470009163483721504653287546542824571327437350454112878946704415003070122222899162742997243819466097104268727510428594698754298620815273561996394496) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G017082P03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (1434065744956470009163483721504653287546542824571327437350454112878946704415003070122222899162742997243819466097104268727510428594698754298620815273561996394496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (683815834501490597326032505752874988339682972226775854754664474906419136245252165852652978497859476682576878593971380580668653771733643674192817341595648000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-547601496970215782851649621201268170201781481107857824052369580607982737329661144720571204518586581119805596094049750317384545332287532716150696739242321910029 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 1434065744956470009163483721504653287546542824571327437350454112878946704415003070122222899162742997243819466097104268727510428594698754298620815273561996394496) * (683815834501490597326032505752874988339682972226775854754664474906419136245252165852652978497859476682576878593971380580668653771733643674192817341595648000000000000000000000 : Int) = (686853293770853906122039186628633390259221804303151376734436783671994456491026751106134163291735106843991830860702292449587230607316480829054771916188865070353185946847785103 : Int) * 1434065744956470009163483721504653287546542824571327437350454112878946704415003070122222899162742997243819466097104268727510428594698754298620815273561996394496 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G017082P03LogY * q11EdgeS004G017082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS004G017082P03LogY) * q11EdgeS004G017082P03LogP6) / ((1 : Rat) - (q11EdgeS004G017082P03LogY ^ 2))))) + ((q11EdgeS004G017082P03LogUp - q11EdgeS004G017082P03LogDown) / q11EdgeS004G017082P03LogDown)) + ((q11EdgeS004G017082P03LogK : Rat) * L2.hi)) = N3.frac (686853293770853906122039186628633390259221804303151376734436783671994456491026751106134163291735106843991830860702292449587230607316480829054771916188865070353185946847785103) (683815834501490597326032505752874988339682972226775854754664474906419136245252165852652978497859476682576878593971380580668653771733643674192817341595648000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (683815834501490597326032505752874988339682972226775854754664474906419136245252165852652978497859476682576878593971380580668653771733643674192817341595648000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1104395575209 : Int) * 683815834501490597326032505752874988339682972226775854754664474906419136245252165852652978497859476682576878593971380580668653771733643674192817341595648000000000000000000000 ≤ (686853292683609655999644979143017670010507892874850615511008064857823123648318956115845801065050188115376132524224231164688809726699443630436724746108818039120713703277875057 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 564948221772388994866953505111008326229940810053681098416176270435889002876973029237381271766006223056498143437691207025802163317417506616370929369917939649925470768418783232 rfl
  have hInt115 : (686853292683609655999644979143017670010507892874850615511008064857823123648318956115845801065050188115376132524224231164688809726699443630436724746108818039120713703277875057 : Int) * 1099511627776 < ((1104395575209 : Int)+1) * 683815834501490597326032505752874988339682972226775854754664474906419136245252165852652978497859476682576878593971380580668653771733643674192817341595648000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 118867612729101602459079000641866662109742162173094756338488204470530133368279136615271706731853253626078735156280173554866490454316137057821887971677708350074529231581216767 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G017082P03LogY * q11EdgeS004G017082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS004G017082P03LogY) * q11EdgeS004G017082P03LogP6) / ((1 : Rat) - (q11EdgeS004G017082P03LogY ^ 2))))) + ((q11EdgeS004G017082P03LogK : Rat) * L2.lo))) = N3.frac (1104395575209) 1099511627776 := root129_rdn_cert (1104395575209 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (683815834501490597326032505752874988339682972226775854754664474906419136245252165852652978497859476682576878593971380580668653771733643674192817341595648000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1104395576959 : Int)-1) * 683815834501490597326032505752874988339682972226775854754664474906419136245252165852652978497859476682576878593971380580668653771733643674192817341595648000000000000000000000 < (686853293770853906122039186628633390259221804303151376734436783671994456491026751106134163291735106843991830860702292449587230607316480829054771916188865070353185946847785103 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8748920835476574498925619610730045191281471894722983783728289549956751226590216438768774580296374317506004853095400695512654086146782118196234448181455646216014699773820927 rfl
  have hInt119 : (686853293770853906122039186628633390259221804303151376734436783671994456491026751106134163291735106843991830860702292449587230607316480829054771916188865070353185946847785103 : Int) * 1099511627776 ≤ (1104395576959 : Int) * 683815834501490597326032505752874988339682972226775854754664474906419136245252165852652978497859476682576878593971380580668653771733643674192817341595648000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 675066913666014022827106886142144943148401500332052870970936185356462385018661949413884203917563102365070873740875979885155999685586861555996582893414192353783985300226179072 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G017082P03LogY * q11EdgeS004G017082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS004G017082P03LogY) * q11EdgeS004G017082P03LogP6) / ((1 : Rat) - (q11EdgeS004G017082P03LogY ^ 2))))) + ((q11EdgeS004G017082P03LogUp - q11EdgeS004G017082P03LogDown) / q11EdgeS004G017082P03LogDown)) + ((q11EdgeS004G017082P03LogK : Rat) * L2.hi))) = N3.frac (1104395576959) 1099511627776 := root129_rup_cert (1104395576959 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G017082P03LogPositive.lo = N3.frac (1104395575209) (1099511627776) := rfl
  have hBridge122 : q11EdgeS004G017082P03LogPositive.hi = N3.frac (1104395576959) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1104395575209 : Int) * 1099511627776 = (1104395575209 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G017082P03LogY * q11EdgeS004G017082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS004G017082P03LogY) * q11EdgeS004G017082P03LogP6) / ((1 : Rat) - (q11EdgeS004G017082P03LogY ^ 2))))) + ((q11EdgeS004G017082P03LogK : Rat) * L2.lo))) = q11EdgeS004G017082P03LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1104395576959 : Int) * 1099511627776 = (1104395576959 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G017082P03LogY * q11EdgeS004G017082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS004G017082P03LogY) * q11EdgeS004G017082P03LogP6) / ((1 : Rat) - (q11EdgeS004G017082P03LogY ^ 2))))) + ((q11EdgeS004G017082P03LogUp - q11EdgeS004G017082P03LogDown) / q11EdgeS004G017082P03LogDown)) + ((q11EdgeS004G017082P03LogK : Rat) * L2.hi))) = q11EdgeS004G017082P03LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G017082P03LogValue : QI := ⟨((1104395575209 : Rat) / 1099511627776), ((1104395576959 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G017082P03LogValue_exact : logI q11EdgeS004G017082P03LogArgument = q11EdgeS004G017082P03LogValue := by
  refine q11LogI082_exact q11EdgeS004G017082P03LogArgument q11EdgeS004G017082P03LogK q11EdgeS004G017082P03LogPositive q11EdgeS004G017082P03LogValue q11EdgeS004G017082P03LogK_exact q11EdgeS004G017082P03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G017082P03LogArgument = N3.frac (21490430114884221845332722101851578244881) (7870847940809788444320537918460501562500) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (7870847940809788444320537918460501562500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7870847940809788444320537918460501562499 rfl
  have hInt7 : (0 : Int) * 7870847940809788444320537918460501562500 < (21490430114884221845332722101851578244881 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21490430114884221845332722101851578244880 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G017082P03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G017082P03LogPositive.lo = N3.frac (1104395575209) (1099511627776) := rfl
  have hBridge10 : q11EdgeS004G017082P03LogPositive.hi = N3.frac (1104395576959) (1099511627776) := rfl
  have hBridge11 : q11EdgeS004G017082P03LogValue.lo = N3.frac (1104395575209) (1099511627776) := rfl
  have hBridge12 : q11EdgeS004G017082P03LogValue.hi = N3.frac (1104395576959) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1104395575209 : Int) * 1099511627776 = (1104395575209 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS004G017082P03LogPositive.lo = q11EdgeS004G017082P03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1104395576959 : Int) * 1099511627776 = (1104395576959 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS004G017082P03LogPositive.hi = q11EdgeS004G017082P03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G017082P03AtanMagnitude : Rat := ((43653445619849087453 : Rat) / 21959104121875000000)
def q11EdgeS004G017082P03AtanReduced : Rat := ((21959104121875000000 : Rat) / 43653445619849087453)
def q11EdgeS004G017082P03AtanRatio : Rat := ((264762623900912547 : Rat) / 109265995361573174906)
def q11EdgeS004G017082P03AtanDown : Rat := ((1332114271 : Rat) / 549755813888)
def q11EdgeS004G017082P03AtanUp : Rat := ((2664228543 : Rat) / 1099511627776)
def q11EdgeS004G017082P03AtanIndex : Nat := 2
theorem q11EdgeS004G017082P03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G017082P03AtanArgument = q11EdgeS004G017082P03AtanMagnitude := by
  have hBridge1 : q11EdgeS004G017082P03AtanArgument = N3.frac (43653445619849087453) (21959104121875000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (21959104121875000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21959104121874999999 rfl
  have hInt5 : (0 : Int) * 21959104121875000000 ≤ (43653445619849087453 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 43653445619849087453 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G017082P03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G017082P03AtanMagnitude = N3.frac (43653445619849087453) (21959104121875000000) := rfl
  have hInt8 : (21959104121875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (21959104121875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (43653445619849087453 : Int) * 21959104121875000000 = (43653445619849087453 : Int) * 21959104121875000000 := rfl
  have hBridge11 : q11EdgeS004G017082P03AtanArgument = q11EdgeS004G017082P03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G017082P03AtanReduced_exact : q11AtanPArg082 q11EdgeS004G017082P03AtanMagnitude = q11EdgeS004G017082P03AtanReduced := by
  have hBridge1 : q11EdgeS004G017082P03AtanMagnitude = N3.frac (43653445619849087453) (21959104121875000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (21959104121875000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21959104121874999999 rfl
  have hInt5 : (1 : Int) * 21959104121875000000 < (43653445619849087453 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21694341497974087452 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G017082P03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (21959104121875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (43653445619849087453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (43653445619849087453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 21959104121875000000 * (43653445619849087453 : Int) = (21959104121875000000 : Int) * 1 * (43653445619849087453 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G017082P03AtanMagnitude) = N3.frac (21959104121875000000) (43653445619849087453) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G017082P03AtanReduced = N3.frac (21959104121875000000) (43653445619849087453) := rfl
  have hInt14 : (43653445619849087453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (43653445619849087453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (21959104121875000000 : Int) * 43653445619849087453 = (21959104121875000000 : Int) * 43653445619849087453 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G017082P03AtanMagnitude) = q11EdgeS004G017082P03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G017082P03AtanIndex_exact : atIdx q11EdgeS004G017082P03AtanReduced = q11EdgeS004G017082P03AtanIndex := by
  have hBridge1 : q11EdgeS004G017082P03AtanReduced = N3.frac (21959104121875000000) (43653445619849087453) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (43653445619849087453 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 43653445619849087452 rfl
  have hInt12 : (1 : Int) * 43653445619849087453 ≤ (21959104121875000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 132019387355150912547 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G017082P03AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (43653445619849087453 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 43653445619849087452 rfl
  have hInt24 : (3 : Int) * 43653445619849087453 ≤ (21959104121875000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 44712496115452737641 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS004G017082P03AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (43653445619849087453 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 43653445619849087452 rfl
  have hInt35 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt36 : (21959104121875000000 : Int) * 8 < (5 : Int) * 43653445619849087453 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 42594395124245437264 rfl
  have hBridge37 : q11EdgeS004G017082P03AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS004G017082P03AtanIndex]
theorem q11EdgeS004G017082P03AtanRatio_exact : (q11EdgeS004G017082P03AtanReduced - (q11EdgeS004G017082P03AtanIndex : Rat) / 4) / (1 + q11EdgeS004G017082P03AtanReduced * ((q11EdgeS004G017082P03AtanIndex : Rat) / 4)) = q11EdgeS004G017082P03AtanRatio := by
  have hBridge1 : q11EdgeS004G017082P03AtanReduced = N3.frac (21959104121875000000) (43653445619849087453) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS004G017082P03AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS004G017082P03AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS004G017082P03AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G017082P03AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (43653445619849087453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (87306891239698174906 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((21959104121875000000 : Int) * 2 - (1 : Int) * 43653445619849087453) * (87306891239698174906 : Int) = (264762623900912547 : Int) * 43653445619849087453 * 2 := rfl
  have hBridge16 : (q11EdgeS004G017082P03AtanReduced - ((q11EdgeS004G017082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (264762623900912547) (87306891239698174906) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (43653445619849087453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (43653445619849087453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (21959104121875000000 : Int) * (1 : Int) * (43653445619849087453 : Int) = (10979552060937500000 : Int) * 43653445619849087453 * 2 := rfl
  have hBridge22 : (q11EdgeS004G017082P03AtanReduced * ((q11EdgeS004G017082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (10979552060937500000) (43653445619849087453) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (43653445619849087453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (43653445619849087453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 43653445619849087453 + (10979552060937500000 : Int) * 1) * (43653445619849087453 : Int) = (54632997680786587453 : Int) * 1 * 43653445619849087453 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G017082P03AtanReduced * ((q11EdgeS004G017082P03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (54632997680786587453) (43653445619849087453) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (87306891239698174906 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (43653445619849087453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (109265995361573174906 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (54632997680786587453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (264762623900912547 : Int) * 43653445619849087453 * (109265995361573174906 : Int) = (264762623900912547 : Int) * 87306891239698174906 * (54632997680786587453 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G017082P03AtanReduced - ((q11EdgeS004G017082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G017082P03AtanReduced * ((q11EdgeS004G017082P03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (264762623900912547) (109265995361573174906) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G017082P03AtanRatio = N3.frac (264762623900912547) (109265995361573174906) := rfl
  have hInt35 : (109265995361573174906 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (109265995361573174906 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (264762623900912547 : Int) * 109265995361573174906 = (264762623900912547 : Int) * 109265995361573174906 := rfl
  have hBridge38 : ((q11EdgeS004G017082P03AtanReduced - ((q11EdgeS004G017082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G017082P03AtanReduced * ((q11EdgeS004G017082P03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G017082P03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G017082P03AtanDown_exact : rdn q11EdgeS004G017082P03AtanRatio = q11EdgeS004G017082P03AtanDown := by
  have hBridge1 : q11EdgeS004G017082P03AtanRatio = N3.frac (264762623900912547) (109265995361573174906) := rfl
  have hInt2 : 0 < (109265995361573174906 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (2664228542 : Int) * 109265995361573174906 ≤ (264762623900912547 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 67194374877668738420 rfl
  have hInt4 : (264762623900912547 : Int) * 1099511627776 < ((2664228542 : Int)+1) * 109265995361573174906 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 42071620483904436485 rfl
  have hBridge5 : (rdn q11EdgeS004G017082P03AtanRatio) = N3.frac (2664228542) 1099511627776 := root129_rdn_cert (2664228542 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G017082P03AtanDown = N3.frac (1332114271) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2664228542 : Int) * 549755813888 = (1332114271 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G017082P03AtanRatio) = q11EdgeS004G017082P03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G017082P03AtanUp_exact : rup q11EdgeS004G017082P03AtanRatio = q11EdgeS004G017082P03AtanUp := by
  have hBridge1 : q11EdgeS004G017082P03AtanRatio = N3.frac (264762623900912547) (109265995361573174906) := rfl
  have hInt2 : 0 < (109265995361573174906 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((2664228543 : Int)-1) * 109265995361573174906 < (264762623900912547 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 67194374877668738419 rfl
  have hInt4 : (264762623900912547 : Int) * 1099511627776 ≤ (2664228543 : Int) * 109265995361573174906 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 42071620483904436486 rfl
  have hBridge5 : (rup q11EdgeS004G017082P03AtanRatio) = N3.frac (2664228543) 1099511627776 := root129_rup_cert (2664228543 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G017082P03AtanUp = N3.frac (2664228543) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2664228543 : Int) * 1099511627776 = (2664228543 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G017082P03AtanRatio) = q11EdgeS004G017082P03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G017082P03AtanH0 : Rat := ((8737771793090533144128217019521991601312862982986363136140012625115024089542448809699505848810748757641216517447484017157 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS004G017082P03AtanH1 : Rat := ((9636938810223011969255535428822350960052591881253162601053969103144358847026081591903953808103483 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS004G017082P03AtanH2 : Rat := ((19131560637999683791791556276619287545585606150629329149771883078651286917 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS004G017082P03AtanH3 : Rat := ((9043000084673516570033533472332448632942626215359 : Rat) / (693 * 2 ^ 156))
def q11EdgeS004G017082P03AtanH4 : Rat := ((3324530033184351213689015 : Rat) / (99 * 2 ^ 78))
def q11EdgeS004G017082P03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G017082P03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G017082P03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G017082P03AtanP1 : Rat := ((1774528431001861441 : Rat) / (1 * 2 ^ 78))
def q11EdgeS004G017082P03AtanP2 : Rat := ((3148951152433928120954261606962596481 : Rat) / (1 * 2 ^ 156))
def q11EdgeS004G017082P03AtanP3 : Rat := ((5587903347830081886425881835762272230794977373556189121 : Rat) / (1 * 2 ^ 234))
def q11EdgeS004G017082P03AtanP4 : Rat := ((9915893360414964016916528467263375110617724241160728404704608957233583361 : Rat) / (1 * 2 ^ 312))
def q11EdgeS004G017082P03AtanP5 : Rat := ((17596034686838941456313048910014325018475552842686896362046793218790638534104998429645083201 : Rat) / (1 * 2 ^ 390))
def q11EdgeS004G017082P03AtanP6 : Rat := ((31224663824690637112575553893137361180635574772967484177161547858173056260229461717599116321916864604318752641 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS004G017082P03AtanH6_exact : hsum (-q11EdgeS004G017082P03AtanDown ^ 2) 6 0 = q11EdgeS004G017082P03AtanH6 := by
  have hBridge1 : q11EdgeS004G017082P03AtanDown = N3.frac (1332114271) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1332114271 : Int) * (1332114271 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1774528431001861441 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G017082P03AtanDown * q11EdgeS004G017082P03AtanDown) = N3.frac (1774528431001861441) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G017082P03AtanDown ^ 2) = (q11EdgeS004G017082P03AtanDown * q11EdgeS004G017082P03AtanDown) := pow_two q11EdgeS004G017082P03AtanDown
  have hBridge8 : (q11EdgeS004G017082P03AtanDown ^ 2) = N3.frac (1774528431001861441) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G017082P03AtanDown ^ 2)) = N3.frac (-1774528431001861441) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1774528431001861441) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G017082P03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G017082P03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G017082P03AtanH5_exact : hsum (-q11EdgeS004G017082P03AtanDown ^ 2) 5 1 = q11EdgeS004G017082P03AtanH5 := by
  have hBridge1 : q11EdgeS004G017082P03AtanDown = N3.frac (1332114271) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1332114271 : Int) * (1332114271 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1774528431001861441 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G017082P03AtanDown * q11EdgeS004G017082P03AtanDown) = N3.frac (1774528431001861441) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G017082P03AtanDown ^ 2) = (q11EdgeS004G017082P03AtanDown * q11EdgeS004G017082P03AtanDown) := pow_two q11EdgeS004G017082P03AtanDown
  have hBridge8 : (q11EdgeS004G017082P03AtanDown ^ 2) = N3.frac (1774528431001861441) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G017082P03AtanDown ^ 2)) = N3.frac (-1774528431001861441) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1774528431001861441) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G017082P03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G017082P03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1774528431001861441 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G017082P03AtanDown ^ 2)) * q11EdgeS004G017082P03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G017082P03AtanDown ^ 2)) * q11EdgeS004G017082P03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G017082P03AtanDown ^ 2)) * q11EdgeS004G017082P03AtanH6)) = q11EdgeS004G017082P03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G017082P03AtanDown ^ 2) 5 0 q11EdgeS004G017082P03AtanH6 q11EdgeS004G017082P03AtanH5 q11EdgeS004G017082P03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_d72423b0d91a5150 : q11EdgeS004G017082P03AtanH4 = N3.frac (3324530033184351213689015) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS004G017082P03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G017082P03AtanH4_exact : hsum (-q11EdgeS004G017082P03AtanDown ^ 2) 4 2 = q11EdgeS004G017082P03AtanH4 := by
  have hBridge1 : q11EdgeS004G017082P03AtanDown = N3.frac (1332114271) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1332114271 : Int) * (1332114271 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1774528431001861441 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G017082P03AtanDown * q11EdgeS004G017082P03AtanDown) = N3.frac (1774528431001861441) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G017082P03AtanDown ^ 2) = (q11EdgeS004G017082P03AtanDown * q11EdgeS004G017082P03AtanDown) := pow_two q11EdgeS004G017082P03AtanDown
  have hBridge8 : (q11EdgeS004G017082P03AtanDown ^ 2) = N3.frac (1774528431001861441) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G017082P03AtanDown ^ 2)) = N3.frac (-1774528431001861441) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1774528431001861441) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G017082P03AtanH4 = N3.frac (3324530033184351213689015) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_d72423b0d91a5150
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G017082P03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1774528431001861441 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-1774528431001861441 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G017082P03AtanDown ^ 2)) * q11EdgeS004G017082P03AtanH5) = N3.frac (-1774528431001861441) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-1774528431001861441 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3324530033184351213689015 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G017082P03AtanDown ^ 2)) * q11EdgeS004G017082P03AtanH5)) = N3.frac (3324530033184351213689015) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3324530033184351213689015 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3324530033184351213689015 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G017082P03AtanDown ^ 2)) * q11EdgeS004G017082P03AtanH5)) = q11EdgeS004G017082P03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G017082P03AtanDown ^ 2) 4 1 q11EdgeS004G017082P03AtanH5 q11EdgeS004G017082P03AtanH4 q11EdgeS004G017082P03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_b9503c919ded7b8e : q11EdgeS004G017082P03AtanH3 = N3.frac (9043000084673516570033533472332448632942626215359) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS004G017082P03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G017082P03AtanH3_exact : hsum (-q11EdgeS004G017082P03AtanDown ^ 2) 3 3 = q11EdgeS004G017082P03AtanH3 := by
  have hBridge1 : q11EdgeS004G017082P03AtanDown = N3.frac (1332114271) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1332114271 : Int) * (1332114271 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1774528431001861441 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G017082P03AtanDown * q11EdgeS004G017082P03AtanDown) = N3.frac (1774528431001861441) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G017082P03AtanDown ^ 2) = (q11EdgeS004G017082P03AtanDown * q11EdgeS004G017082P03AtanDown) := pow_two q11EdgeS004G017082P03AtanDown
  have hBridge8 : (q11EdgeS004G017082P03AtanDown ^ 2) = N3.frac (1774528431001861441) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G017082P03AtanDown ^ 2)) = N3.frac (-1774528431001861441) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1774528431001861441) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G017082P03AtanH3 = N3.frac (9043000084673516570033533472332448632942626215359) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_b9503c919ded7b8e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G017082P03AtanH4 = N3.frac (3324530033184351213689015) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_d72423b0d91a5150
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-1774528431001861441 : Int) * (3324530033184351213689015 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-5899473063605193109490014221793025493770615 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G017082P03AtanDown ^ 2)) * q11EdgeS004G017082P03AtanH4) = N3.frac (-5899473063605193109490014221793025493770615) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-5899473063605193109490014221793025493770615 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9043000084673516570033533472332448632942626215359 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G017082P03AtanDown ^ 2)) * q11EdgeS004G017082P03AtanH4)) = N3.frac (9043000084673516570033533472332448632942626215359) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9043000084673516570033533472332448632942626215359 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9043000084673516570033533472332448632942626215359 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G017082P03AtanDown ^ 2)) * q11EdgeS004G017082P03AtanH4)) = q11EdgeS004G017082P03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G017082P03AtanDown ^ 2) 3 2 q11EdgeS004G017082P03AtanH4 q11EdgeS004G017082P03AtanH3 q11EdgeS004G017082P03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_2ba42d3d723f8138 : q11EdgeS004G017082P03AtanH2 = N3.frac (19131560637999683791791556276619287545585606150629329149771883078651286917) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS004G017082P03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G017082P03AtanH2_exact : hsum (-q11EdgeS004G017082P03AtanDown ^ 2) 2 4 = q11EdgeS004G017082P03AtanH2 := by
  have hBridge1 : q11EdgeS004G017082P03AtanDown = N3.frac (1332114271) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1332114271 : Int) * (1332114271 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1774528431001861441 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G017082P03AtanDown * q11EdgeS004G017082P03AtanDown) = N3.frac (1774528431001861441) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G017082P03AtanDown ^ 2) = (q11EdgeS004G017082P03AtanDown * q11EdgeS004G017082P03AtanDown) := pow_two q11EdgeS004G017082P03AtanDown
  have hBridge8 : (q11EdgeS004G017082P03AtanDown ^ 2) = N3.frac (1774528431001861441) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G017082P03AtanDown ^ 2)) = N3.frac (-1774528431001861441) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1774528431001861441) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G017082P03AtanH2 = N3.frac (19131560637999683791791556276619287545585606150629329149771883078651286917) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_2ba42d3d723f8138
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G017082P03AtanH3 = N3.frac (9043000084673516570033533472332448632942626215359) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_b9503c919ded7b8e
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-1774528431001861441 : Int) * (9043000084673516570033533472332448632942626215359 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-16047060751805395517394722525401721773584045396476227726813944072319 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G017082P03AtanDown ^ 2)) * q11EdgeS004G017082P03AtanH3) = N3.frac (-16047060751805395517394722525401721773584045396476227726813944072319) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-16047060751805395517394722525401721773584045396476227726813944072319 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19131560637999683791791556276619287545585606150629329149771883078651286917 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G017082P03AtanDown ^ 2)) * q11EdgeS004G017082P03AtanH3)) = N3.frac (19131560637999683791791556276619287545585606150629329149771883078651286917) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19131560637999683791791556276619287545585606150629329149771883078651286917 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19131560637999683791791556276619287545585606150629329149771883078651286917 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G017082P03AtanDown ^ 2)) * q11EdgeS004G017082P03AtanH3)) = q11EdgeS004G017082P03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G017082P03AtanDown ^ 2) 2 3 q11EdgeS004G017082P03AtanH3 q11EdgeS004G017082P03AtanH2 q11EdgeS004G017082P03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_4dadd57d4d987ea8 : q11EdgeS004G017082P03AtanH1 = N3.frac (9636938810223011969255535428822350960052591881253162601053969103144358847026081591903953808103483) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS004G017082P03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G017082P03AtanH1_exact : hsum (-q11EdgeS004G017082P03AtanDown ^ 2) 1 5 = q11EdgeS004G017082P03AtanH1 := by
  have hBridge1 : q11EdgeS004G017082P03AtanDown = N3.frac (1332114271) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1332114271 : Int) * (1332114271 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1774528431001861441 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G017082P03AtanDown * q11EdgeS004G017082P03AtanDown) = N3.frac (1774528431001861441) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G017082P03AtanDown ^ 2) = (q11EdgeS004G017082P03AtanDown * q11EdgeS004G017082P03AtanDown) := pow_two q11EdgeS004G017082P03AtanDown
  have hBridge8 : (q11EdgeS004G017082P03AtanDown ^ 2) = N3.frac (1774528431001861441) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G017082P03AtanDown ^ 2)) = N3.frac (-1774528431001861441) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1774528431001861441) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G017082P03AtanH1 = N3.frac (9636938810223011969255535428822350960052591881253162601053969103144358847026081591903953808103483) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_4dadd57d4d987ea8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G017082P03AtanH2 = N3.frac (19131560637999683791791556276619287545585606150629329149771883078651286917) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_2ba42d3d723f8138
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1774528431001861441 : Int) * (19131560637999683791791556276619287545585606150629329149771883078651286917 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-33949498281566550128909559807994502578912973141888355535025897296556398292764644957170067397 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G017082P03AtanDown ^ 2)) * q11EdgeS004G017082P03AtanH2) = N3.frac (-33949498281566550128909559807994502578912973141888355535025897296556398292764644957170067397) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-33949498281566550128909559807994502578912973141888355535025897296556398292764644957170067397 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9636938810223011969255535428822350960052591881253162601053969103144358847026081591903953808103483 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G017082P03AtanDown ^ 2)) * q11EdgeS004G017082P03AtanH2)) = N3.frac (9636938810223011969255535428822350960052591881253162601053969103144358847026081591903953808103483) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9636938810223011969255535428822350960052591881253162601053969103144358847026081591903953808103483 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9636938810223011969255535428822350960052591881253162601053969103144358847026081591903953808103483 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G017082P03AtanDown ^ 2)) * q11EdgeS004G017082P03AtanH2)) = q11EdgeS004G017082P03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G017082P03AtanDown ^ 2) 1 4 q11EdgeS004G017082P03AtanH2 q11EdgeS004G017082P03AtanH1 q11EdgeS004G017082P03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_eb84363279c84e4d : q11EdgeS004G017082P03AtanH0 = N3.frac (8737771793090533144128217019521991601312862982986363136140012625115024089542448809699505848810748757641216517447484017157) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS004G017082P03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G017082P03AtanH0_exact : hsum (-q11EdgeS004G017082P03AtanDown ^ 2) 0 6 = q11EdgeS004G017082P03AtanH0 := by
  have hBridge1 : q11EdgeS004G017082P03AtanDown = N3.frac (1332114271) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1332114271 : Int) * (1332114271 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1774528431001861441 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G017082P03AtanDown * q11EdgeS004G017082P03AtanDown) = N3.frac (1774528431001861441) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G017082P03AtanDown ^ 2) = (q11EdgeS004G017082P03AtanDown * q11EdgeS004G017082P03AtanDown) := pow_two q11EdgeS004G017082P03AtanDown
  have hBridge8 : (q11EdgeS004G017082P03AtanDown ^ 2) = N3.frac (1774528431001861441) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G017082P03AtanDown ^ 2)) = N3.frac (-1774528431001861441) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1774528431001861441) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G017082P03AtanH0 = N3.frac (8737771793090533144128217019521991601312862982986363136140012625115024089542448809699505848810748757641216517447484017157) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_eb84363279c84e4d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G017082P03AtanH1 = N3.frac (9636938810223011969255535428822350960052591881253162601053969103144358847026081591903953808103483) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_4dadd57d4d987ea8
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1774528431001861441 : Int) * (9636938810223011969255535428822350960052591881253162601053969103144358847026081591903953808103483 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-17101021906565986782913085856196101619997632054316944200920210507170504772615487721835872530134864061305682955499003 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G017082P03AtanDown ^ 2)) * q11EdgeS004G017082P03AtanH1) = N3.frac (-17101021906565986782913085856196101619997632054316944200920210507170504772615487721835872530134864061305682955499003) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-17101021906565986782913085856196101619997632054316944200920210507170504772615487721835872530134864061305682955499003 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8737771793090533144128217019521991601312862982986363136140012625115024089542448809699505848810748757641216517447484017157 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G017082P03AtanDown ^ 2)) * q11EdgeS004G017082P03AtanH1)) = N3.frac (8737771793090533144128217019521991601312862982986363136140012625115024089542448809699505848810748757641216517447484017157) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8737771793090533144128217019521991601312862982986363136140012625115024089542448809699505848810748757641216517447484017157 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8737771793090533144128217019521991601312862982986363136140012625115024089542448809699505848810748757641216517447484017157 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G017082P03AtanDown ^ 2)) * q11EdgeS004G017082P03AtanH1)) = q11EdgeS004G017082P03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G017082P03AtanDown ^ 2) 0 5 q11EdgeS004G017082P03AtanH1 q11EdgeS004G017082P03AtanH0 q11EdgeS004G017082P03AtanH1_exact hBridge33
theorem q11EdgeS004G017082P03AtanP0_exact : (q11EdgeS004G017082P03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G017082P03AtanP0 := by
  have hBridge1 : q11EdgeS004G017082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G017082P03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_b1d5cae0c596a32c : q11EdgeS004G017082P03AtanP1 = N3.frac (1774528431001861441) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS004G017082P03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G017082P03AtanP1_exact : (q11EdgeS004G017082P03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G017082P03AtanP1 := by
  have hBridge1 : q11EdgeS004G017082P03AtanP1 = N3.frac (1774528431001861441) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_b1d5cae0c596a32c
  have hBridge2 : q11EdgeS004G017082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G017082P03AtanDown = N3.frac (1332114271) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1332114271 : Int) * (1332114271 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1774528431001861441 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G017082P03AtanDown * q11EdgeS004G017082P03AtanDown) = N3.frac (1774528431001861441) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G017082P03AtanDown ^ 2) = (q11EdgeS004G017082P03AtanDown * q11EdgeS004G017082P03AtanDown) := pow_two q11EdgeS004G017082P03AtanDown
  have hBridge10 : (q11EdgeS004G017082P03AtanDown ^ 2) = N3.frac (1774528431001861441) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1774528431001861441 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1774528431001861441 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G017082P03AtanP0 * (q11EdgeS004G017082P03AtanDown ^ 2)) = N3.frac (1774528431001861441) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1774528431001861441 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (1774528431001861441 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G017082P03AtanP0 * (q11EdgeS004G017082P03AtanDown ^ 2)) = q11EdgeS004G017082P03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G017082P03AtanDown ^ 2) 0 q11EdgeS004G017082P03AtanP0 q11EdgeS004G017082P03AtanP1 q11EdgeS004G017082P03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_5b5e8703c2569ea2 : q11EdgeS004G017082P03AtanP2 = N3.frac (3148951152433928120954261606962596481) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS004G017082P03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G017082P03AtanP2_exact : (q11EdgeS004G017082P03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G017082P03AtanP2 := by
  have hBridge1 : q11EdgeS004G017082P03AtanP2 = N3.frac (3148951152433928120954261606962596481) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_5b5e8703c2569ea2
  have hBridge2 : q11EdgeS004G017082P03AtanP1 = N3.frac (1774528431001861441) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_b1d5cae0c596a32c
  have hBridge3 : q11EdgeS004G017082P03AtanDown = N3.frac (1332114271) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1332114271 : Int) * (1332114271 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1774528431001861441 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G017082P03AtanDown * q11EdgeS004G017082P03AtanDown) = N3.frac (1774528431001861441) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G017082P03AtanDown ^ 2) = (q11EdgeS004G017082P03AtanDown * q11EdgeS004G017082P03AtanDown) := pow_two q11EdgeS004G017082P03AtanDown
  have hBridge10 : (q11EdgeS004G017082P03AtanDown ^ 2) = N3.frac (1774528431001861441) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1774528431001861441 : Int) * (1774528431001861441 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (3148951152433928120954261606962596481 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G017082P03AtanP1 * (q11EdgeS004G017082P03AtanDown ^ 2)) = N3.frac (3148951152433928120954261606962596481) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3148951152433928120954261606962596481 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (3148951152433928120954261606962596481 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G017082P03AtanP1 * (q11EdgeS004G017082P03AtanDown ^ 2)) = q11EdgeS004G017082P03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G017082P03AtanDown ^ 2) 1 q11EdgeS004G017082P03AtanP1 q11EdgeS004G017082P03AtanP2 q11EdgeS004G017082P03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_afe82db21d8c5148 : q11EdgeS004G017082P03AtanP3 = N3.frac (5587903347830081886425881835762272230794977373556189121) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS004G017082P03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G017082P03AtanP3_exact : (q11EdgeS004G017082P03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G017082P03AtanP3 := by
  have hBridge1 : q11EdgeS004G017082P03AtanP3 = N3.frac (5587903347830081886425881835762272230794977373556189121) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_afe82db21d8c5148
  have hBridge2 : q11EdgeS004G017082P03AtanP2 = N3.frac (3148951152433928120954261606962596481) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_5b5e8703c2569ea2
  have hBridge3 : q11EdgeS004G017082P03AtanDown = N3.frac (1332114271) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1332114271 : Int) * (1332114271 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1774528431001861441 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G017082P03AtanDown * q11EdgeS004G017082P03AtanDown) = N3.frac (1774528431001861441) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G017082P03AtanDown ^ 2) = (q11EdgeS004G017082P03AtanDown * q11EdgeS004G017082P03AtanDown) := pow_two q11EdgeS004G017082P03AtanDown
  have hBridge10 : (q11EdgeS004G017082P03AtanDown ^ 2) = N3.frac (1774528431001861441) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3148951152433928120954261606962596481 : Int) * (1774528431001861441 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (5587903347830081886425881835762272230794977373556189121 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G017082P03AtanP2 * (q11EdgeS004G017082P03AtanDown ^ 2)) = N3.frac (5587903347830081886425881835762272230794977373556189121) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5587903347830081886425881835762272230794977373556189121 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (5587903347830081886425881835762272230794977373556189121 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G017082P03AtanP2 * (q11EdgeS004G017082P03AtanDown ^ 2)) = q11EdgeS004G017082P03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G017082P03AtanDown ^ 2) 2 q11EdgeS004G017082P03AtanP2 q11EdgeS004G017082P03AtanP3 q11EdgeS004G017082P03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_2116d0e828343127 : q11EdgeS004G017082P03AtanP4 = N3.frac (9915893360414964016916528467263375110617724241160728404704608957233583361) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS004G017082P03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G017082P03AtanP4_exact : (q11EdgeS004G017082P03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G017082P03AtanP4 := by
  have hBridge1 : q11EdgeS004G017082P03AtanP4 = N3.frac (9915893360414964016916528467263375110617724241160728404704608957233583361) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_2116d0e828343127
  have hBridge2 : q11EdgeS004G017082P03AtanP3 = N3.frac (5587903347830081886425881835762272230794977373556189121) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_afe82db21d8c5148
  have hBridge3 : q11EdgeS004G017082P03AtanDown = N3.frac (1332114271) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1332114271 : Int) * (1332114271 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1774528431001861441 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G017082P03AtanDown * q11EdgeS004G017082P03AtanDown) = N3.frac (1774528431001861441) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G017082P03AtanDown ^ 2) = (q11EdgeS004G017082P03AtanDown * q11EdgeS004G017082P03AtanDown) := pow_two q11EdgeS004G017082P03AtanDown
  have hBridge10 : (q11EdgeS004G017082P03AtanDown ^ 2) = N3.frac (1774528431001861441) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5587903347830081886425881835762272230794977373556189121 : Int) * (1774528431001861441 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (9915893360414964016916528467263375110617724241160728404704608957233583361 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G017082P03AtanP3 * (q11EdgeS004G017082P03AtanDown ^ 2)) = N3.frac (9915893360414964016916528467263375110617724241160728404704608957233583361) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9915893360414964016916528467263375110617724241160728404704608957233583361 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (9915893360414964016916528467263375110617724241160728404704608957233583361 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G017082P03AtanP3 * (q11EdgeS004G017082P03AtanDown ^ 2)) = q11EdgeS004G017082P03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G017082P03AtanDown ^ 2) 3 q11EdgeS004G017082P03AtanP3 q11EdgeS004G017082P03AtanP4 q11EdgeS004G017082P03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_82cdf3840e8b5a25 : q11EdgeS004G017082P03AtanP5 = N3.frac (17596034686838941456313048910014325018475552842686896362046793218790638534104998429645083201) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS004G017082P03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G017082P03AtanP5_exact : (q11EdgeS004G017082P03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G017082P03AtanP5 := by
  have hBridge1 : q11EdgeS004G017082P03AtanP5 = N3.frac (17596034686838941456313048910014325018475552842686896362046793218790638534104998429645083201) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_82cdf3840e8b5a25
  have hBridge2 : q11EdgeS004G017082P03AtanP4 = N3.frac (9915893360414964016916528467263375110617724241160728404704608957233583361) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_2116d0e828343127
  have hBridge3 : q11EdgeS004G017082P03AtanDown = N3.frac (1332114271) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1332114271 : Int) * (1332114271 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1774528431001861441 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G017082P03AtanDown * q11EdgeS004G017082P03AtanDown) = N3.frac (1774528431001861441) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G017082P03AtanDown ^ 2) = (q11EdgeS004G017082P03AtanDown * q11EdgeS004G017082P03AtanDown) := pow_two q11EdgeS004G017082P03AtanDown
  have hBridge10 : (q11EdgeS004G017082P03AtanDown ^ 2) = N3.frac (1774528431001861441) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (9915893360414964016916528467263375110617724241160728404704608957233583361 : Int) * (1774528431001861441 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (17596034686838941456313048910014325018475552842686896362046793218790638534104998429645083201 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G017082P03AtanP4 * (q11EdgeS004G017082P03AtanDown ^ 2)) = N3.frac (17596034686838941456313048910014325018475552842686896362046793218790638534104998429645083201) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (17596034686838941456313048910014325018475552842686896362046793218790638534104998429645083201 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (17596034686838941456313048910014325018475552842686896362046793218790638534104998429645083201 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G017082P03AtanP4 * (q11EdgeS004G017082P03AtanDown ^ 2)) = q11EdgeS004G017082P03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G017082P03AtanDown ^ 2) 4 q11EdgeS004G017082P03AtanP4 q11EdgeS004G017082P03AtanP5 q11EdgeS004G017082P03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_fb0368914ad56b4c : q11EdgeS004G017082P03AtanP6 = N3.frac (31224663824690637112575553893137361180635574772967484177161547858173056260229461717599116321916864604318752641) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS004G017082P03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G017082P03AtanP6_exact : (q11EdgeS004G017082P03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G017082P03AtanP6 := by
  have hBridge1 : q11EdgeS004G017082P03AtanP6 = N3.frac (31224663824690637112575553893137361180635574772967484177161547858173056260229461717599116321916864604318752641) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_fb0368914ad56b4c
  have hBridge2 : q11EdgeS004G017082P03AtanP5 = N3.frac (17596034686838941456313048910014325018475552842686896362046793218790638534104998429645083201) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_82cdf3840e8b5a25
  have hBridge3 : q11EdgeS004G017082P03AtanDown = N3.frac (1332114271) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1332114271 : Int) * (1332114271 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1774528431001861441 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G017082P03AtanDown * q11EdgeS004G017082P03AtanDown) = N3.frac (1774528431001861441) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G017082P03AtanDown ^ 2) = (q11EdgeS004G017082P03AtanDown * q11EdgeS004G017082P03AtanDown) := pow_two q11EdgeS004G017082P03AtanDown
  have hBridge10 : (q11EdgeS004G017082P03AtanDown ^ 2) = N3.frac (1774528431001861441) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (17596034686838941456313048910014325018475552842686896362046793218790638534104998429645083201 : Int) * (1774528431001861441 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (31224663824690637112575553893137361180635574772967484177161547858173056260229461717599116321916864604318752641 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G017082P03AtanP5 * (q11EdgeS004G017082P03AtanDown ^ 2)) = N3.frac (31224663824690637112575553893137361180635574772967484177161547858173056260229461717599116321916864604318752641) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (31224663824690637112575553893137361180635574772967484177161547858173056260229461717599116321916864604318752641 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (31224663824690637112575553893137361180635574772967484177161547858173056260229461717599116321916864604318752641 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G017082P03AtanP5 * (q11EdgeS004G017082P03AtanDown ^ 2)) = q11EdgeS004G017082P03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G017082P03AtanDown ^ 2) 5 q11EdgeS004G017082P03AtanP5 q11EdgeS004G017082P03AtanP6 q11EdgeS004G017082P03AtanP5_exact hBridge19
def q11EdgeS004G017082P03AtanSeries : QI := ⟨((45732526317045027758504932747747568827954754302237188788770911134623826787836645799484389201933184775721104376573225751035183818185190305954066982281689769 : Rat) / (45045 * 2 ^ 507)), ((45732526334210452984210971573746886281235275308050313519102744076388511186489139281836040893400103130139514750818328367878849519593219450614625402763068759 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS004G017082P03AtanShifted : QI := ⟨((838892451661324854318769958427829406573099917988389549610655320875145317280124647418004574041568879911474310107658917730234043663937570413652010805781233082421756825600089 : Rat) / (4295825958251953125 * 2 ^ 507)), ((167778490332592375367472932867843228429215926469385708361504394462679323344469137161840081374960831316690884317326730364779603725411479344183700022438278308109014899117243 : Rat) / (859165191650390625 * 2 ^ 507))⟩
def q11EdgeS004G017082P03AtanPositive : QI := ⟨((397684717149353350461945246523401851085662804339499217368177791247101368896368305528799712270055949725464311629886479947970132980148386266341294410633375601644034899030853 : Rat) / (859165191650390625 * 2 ^ 507)), ((1988423585748403774837320564989130958685299115077861202317272126287284135955451412450959185861923751210234097686806813567331881727053038363985790419703343078287289987727271 : Rat) / (4295825958251953125 * 2 ^ 507))⟩
def q11EdgeS004G017082P03AtanValue : QI := ⟨((1214658665563 : Rat) / 1099511627776), ((1214658665565 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_9374ecb3e73fc5d0 : q11EdgeS004G017082P03AtanSeries.lo = N3.frac (45732526317045027758504932747747568827954754302237188788770911134623826787836645799484389201933184775721104376573225751035183818185190305954066982281689769) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G017082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_5cffe60fca1a2796 : q11EdgeS004G017082P03AtanSeries.hi = N3.frac (45732526334210452984210971573746886281235275308050313519102744076388511186489139281836040893400103130139514750818328367878849519593219450614625402763068759) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G017082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G017082P03AtanSeries_exact : atser q11EdgeS004G017082P03AtanRatio = q11EdgeS004G017082P03AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G017082P03AtanRatio q11EdgeS004G017082P03AtanDown q11EdgeS004G017082P03AtanUp q11EdgeS004G017082P03AtanH0 q11EdgeS004G017082P03AtanP6 q11EdgeS004G017082P03AtanSeries
    q11EdgeS004G017082P03AtanDown_exact q11EdgeS004G017082P03AtanUp_exact q11EdgeS004G017082P03AtanH0_exact q11EdgeS004G017082P03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G017082P03AtanDown = N3.frac (1332114271) (549755813888) := rfl
  have hBridge5 : q11EdgeS004G017082P03AtanUp = N3.frac (2664228543) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G017082P03AtanH0 = N3.frac (8737771793090533144128217019521991601312862982986363136140012625115024089542448809699505848810748757641216517447484017157) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_eb84363279c84e4d
  have hBridge7 : q11EdgeS004G017082P03AtanP6 = N3.frac (31224663824690637112575553893137361180635574772967484177161547858173056260229461717599116321916864604318752641) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_fb0368914ad56b4c
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (1332114271 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1332114271 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS004G017082P03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (1332114271 : Int) * (8737771793090533144128217019521991601312862982986363136140012625115024089542448809699505848810748757641216517447484017157 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (11639710502317158396291697745490330610451007115503764532040426672035896606188277919687674962848766798249384820692713952299248547547 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G017082P03AtanDown * q11EdgeS004G017082P03AtanH0) = N3.frac (11639710502317158396291697745490330610451007115503764532040426672035896606188277919687674962848766798249384820692713952299248547547) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (1332114271 : Int) * (31224663824690637112575553893137361180635574772967484177161547858173056260229461717599116321916864604318752641 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (41594820288047839857744128906777887792006058005357570691363590174321812231937555688661954709414485414987778625995039711 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS004G017082P03AtanDown * q11EdgeS004G017082P03AtanP6) = N3.frac (41594820288047839857744128906777887792006058005357570691363590174321812231937555688661954709414485414987778625995039711) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (41594820288047839857744128906777887792006058005357570691363590174321812231937555688661954709414485414987778625995039711 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (41594820288047839857744128906777887792006058005357570691363590174321812231937555688661954709414485414987778625995039711 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS004G017082P03AtanDown * q11EdgeS004G017082P03AtanP6) / (13 : Rat)) = N3.frac (41594820288047839857744128906777887792006058005357570691363590174321812231937555688661954709414485414987778625995039711) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((11639710502317158396291697745490330610451007115503764532040426672035896606188277919687674962848766798249384820692713952299248547547 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (41594820288047839857744128906777887792006058005357570691363590174321812231937555688661954709414485414987778625995039711 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (45732526317045027758504932747747568827954754302237188788770911134623826787836645799484389201933184775721104376573225751035183818185190305954066982281689769 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS004G017082P03AtanDown * q11EdgeS004G017082P03AtanH0) - ((q11EdgeS004G017082P03AtanDown * q11EdgeS004G017082P03AtanP6) / (13 : Rat))) = N3.frac (45732526317045027758504932747747568827954754302237188788770911134623826787836645799484389201933184775721104376573225751035183818185190305954066982281689769) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((11639710502317158396291697745490330610451007115503764532040426672035896606188277919687674962848766798249384820692713952299248547547 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (41594820288047839857744128906777887792006058005357570691363590174321812231937555688661954709414485414987778625995039711 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (45732526317045027758504932747747857080059350473767402955584235105386225389818622927449280351613092825879871703834148178381320060569116171259945127906886999 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS004G017082P03AtanDown * q11EdgeS004G017082P03AtanH0) + ((q11EdgeS004G017082P03AtanDown * q11EdgeS004G017082P03AtanP6) / (13 : Rat))) = N3.frac (45732526317045027758504932747747857080059350473767402955584235105386225389818622927449280351613092825879871703834148178381320060569116171259945127906886999) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((2664228543 : Int) * 549755813888 - (1332114271 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS004G017082P03AtanUp - q11EdgeS004G017082P03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((45732526317045027758504932747747857080059350473767402955584235105386225389818622927449280351613092825879871703834148178381320060569116171259945127906886999 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 507 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (45732526334210452984210971573746886281235275308050313519102744076388511186489139281836040893400103130139514750818328367878849519593219450614625402763068759 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS004G017082P03AtanDown * q11EdgeS004G017082P03AtanH0) + ((q11EdgeS004G017082P03AtanDown * q11EdgeS004G017082P03AtanP6) / (13 : Rat))) + (q11EdgeS004G017082P03AtanUp - q11EdgeS004G017082P03AtanDown)) = N3.frac (45732526334210452984210971573746886281235275308050313519102744076388511186489139281836040893400103130139514750818328367878849519593219450614625402763068759) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS004G017082P03AtanSeries.lo = N3.frac (45732526317045027758504932747747568827954754302237188788770911134623826787836645799484389201933184775721104376573225751035183818185190305954066982281689769) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_9374ecb3e73fc5d0
  have hBridge52 : q11EdgeS004G017082P03AtanSeries.hi = N3.frac (45732526334210452984210971573746886281235275308050313519102744076388511186489139281836040893400103130139514750818328367878849519593219450614625402763068759) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_5cffe60fca1a2796
  have hInt53 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (45732526317045027758504932747747568827954754302237188788770911134623826787836645799484389201933184775721104376573225751035183818185190305954066982281689769 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (45732526317045027758504932747747568827954754302237188788770911134623826787836645799484389201933184775721104376573225751035183818185190305954066982281689769 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS004G017082P03AtanDown * q11EdgeS004G017082P03AtanH0) - ((q11EdgeS004G017082P03AtanDown * q11EdgeS004G017082P03AtanP6) / (13 : Rat))) = q11EdgeS004G017082P03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (45732526334210452984210971573746886281235275308050313519102744076388511186489139281836040893400103130139514750818328367878849519593219450614625402763068759 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (45732526334210452984210971573746886281235275308050313519102744076388511186489139281836040893400103130139514750818328367878849519593219450614625402763068759 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS004G017082P03AtanDown * q11EdgeS004G017082P03AtanH0) + ((q11EdgeS004G017082P03AtanDown * q11EdgeS004G017082P03AtanP6) / (13 : Rat))) + (q11EdgeS004G017082P03AtanUp - q11EdgeS004G017082P03AtanDown)) = q11EdgeS004G017082P03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_ca6709d02a361fc6 : q11EdgeS004G017082P03AtanShifted.lo = N3.frac (838892451661324854318769958427829406573099917988389549610655320875145317280124647418004574041568879911474310107658917730234043663937570413652010805781233082421756825600089) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G017082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_cd0728c63a09f644 : q11EdgeS004G017082P03AtanShifted.hi = N3.frac (167778490332592375367472932867843228429215926469385708361504394462679323344469137161840081374960831316690884317326730364779603725411479344183700022438278308109014899117243) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G017082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G017082P03AtanShifted_exact : atanS q11EdgeS004G017082P03AtanReduced = q11EdgeS004G017082P03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G017082P03AtanReduced q11EdgeS004G017082P03AtanRatio q11EdgeS004G017082P03AtanIndex q11EdgeS004G017082P03AtanSeries q11EdgeS004G017082P03AtanShifted
    q11EdgeS004G017082P03AtanIndex_exact q11EdgeS004G017082P03AtanRatio_exact q11EdgeS004G017082P03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G017082P03AtanSeries.lo = N3.frac (45732526317045027758504932747747568827954754302237188788770911134623826787836645799484389201933184775721104376573225751035183818185190305954066982281689769) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_9374ecb3e73fc5d0
  have hBridge9 : q11EdgeS004G017082P03AtanSeries.hi = N3.frac (45732526334210452984210971573746886281235275308050313519102744076388511186489139281836040893400103130139514750818328367878849519593219450614625402763068759) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_5cffe60fca1a2796
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((463647609000806116214 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (45732526317045027758504932747747568827954754302237188788770911134623826787836645799484389201933184775721104376573225751035183818185190305954066982281689769 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (838892451661324854318769958427829406573099917988389549610655320875145317280124647418004574041568879911474310107658917730234043663937570413652010805781233082421756825600089 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS004G017082P03AtanSeries.lo) = N3.frac (838892451661324854318769958427829406573099917988389549610655320875145317280124647418004574041568879911474310107658917730234043663937570413652010805781233082421756825600089) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt18 : ((463647609000806116215 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (45732526334210452984210971573746886281235275308050313519102744076388511186489139281836040893400103130139514750818328367878849519593219450614625402763068759 : Int) * 1000000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (167778490332592375367472932867843228429215926469385708361504394462679323344469137161840081374960831316690884317326730364779603725411479344183700022438278308109014899117243 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS004G017082P03AtanSeries.hi) = N3.frac (167778490332592375367472932867843228429215926469385708361504394462679323344469137161840081374960831316690884317326730364779603725411479344183700022438278308109014899117243) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G017082P03AtanShifted.lo = N3.frac (838892451661324854318769958427829406573099917988389549610655320875145317280124647418004574041568879911474310107658917730234043663937570413652010805781233082421756825600089) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ca6709d02a361fc6
  have hBridge21 : q11EdgeS004G017082P03AtanShifted.hi = N3.frac (167778490332592375367472932867843228429215926469385708361504394462679323344469137161840081374960831316690884317326730364779603725411479344183700022438278308109014899117243) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_cd0728c63a09f644
  have hInt22 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (838892451661324854318769958427829406573099917988389549610655320875145317280124647418004574041568879911474310107658917730234043663937570413652010805781233082421756825600089 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (838892451661324854318769958427829406573099917988389549610655320875145317280124647418004574041568879911474310107658917730234043663937570413652010805781233082421756825600089 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS004G017082P03AtanSeries.lo) = q11EdgeS004G017082P03AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt27 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt28 : (167778490332592375367472932867843228429215926469385708361504394462679323344469137161840081374960831316690884317326730364779603725411479344183700022438278308109014899117243 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (167778490332592375367472932867843228429215926469385708361504394462679323344469137161840081374960831316690884317326730364779603725411479344183700022438278308109014899117243 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS004G017082P03AtanSeries.hi) = q11EdgeS004G017082P03AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G017082P03AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_754e06a574a80f9b : q11EdgeS004G017082P03AtanPositive.lo = N3.frac (397684717149353350461945246523401851085662804339499217368177791247101368896368305528799712270055949725464311629886479947970132980148386266341294410633375601644034899030853) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G017082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_3af39e5a644ffb8a : q11EdgeS004G017082P03AtanPositive.hi = N3.frac (1988423585748403774837320564989130958685299115077861202317272126287284135955451412450959185861923751210234097686806813567331881727053038363985790419703343078287289987727271) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G017082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G017082P03AtanPositive_exact : atanP q11EdgeS004G017082P03AtanMagnitude = q11EdgeS004G017082P03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G017082P03AtanMagnitude q11EdgeS004G017082P03AtanReduced q11EdgeS004G017082P03AtanShifted q11EdgeS004G017082P03AtanPositive
    q11EdgeS004G017082P03AtanReduced_exact q11EdgeS004G017082P03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G017082P03AtanMagnitude = N3.frac (43653445619849087453) (21959104121875000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (21959104121875000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21959104121874999999 rfl
  have hInt7 : (1 : Int) * 21959104121875000000 < (43653445619849087453 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21694341497974087452 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G017082P03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G017082P03AtanShifted.lo = N3.frac (838892451661324854318769958427829406573099917988389549610655320875145317280124647418004574041568879911474310107658917730234043663937570413652010805781233082421756825600089) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ca6709d02a361fc6
  have hBridge24 : q11EdgeS004G017082P03AtanShifted.hi = N3.frac (167778490332592375367472932867843228429215926469385708361504394462679323344469137161840081374960831316690884317326730364779603725411479344183700022438278308109014899117243) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_cd0728c63a09f644
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt32 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) - (167778490332592375367472932867843228429215926469385708361504394462679323344469137161840081374960831316690884317326730364779603725411479344183700022438278308109014899117243 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (397684717149353350461945246523401851085662804339499217368177791247101368896368305528799712270055949725464311629886479947970132980148386266341294410633375601644034899030853 : Int) * 100000000000000000000 * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G017082P03AtanShifted.hi) = N3.frac (397684717149353350461945246523401851085662804339499217368177791247101368896368305528799712270055949725464311629886479947970132980148386266341294410633375601644034899030853) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) - (838892451661324854318769958427829406573099917988389549610655320875145317280124647418004574041568879911474310107658917730234043663937570413652010805781233082421756825600089 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (1988423585748403774837320564989130958685299115077861202317272126287284135955451412450959185861923751210234097686806813567331881727053038363985790419703343078287289987727271 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G017082P03AtanShifted.lo) = N3.frac (1988423585748403774837320564989130958685299115077861202317272126287284135955451412450959185861923751210234097686806813567331881727053038363985790419703343078287289987727271) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G017082P03AtanPositive.lo = N3.frac (397684717149353350461945246523401851085662804339499217368177791247101368896368305528799712270055949725464311629886479947970132980148386266341294410633375601644034899030853) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_754e06a574a80f9b
  have hBridge46 : q11EdgeS004G017082P03AtanPositive.hi = N3.frac (1988423585748403774837320564989130958685299115077861202317272126287284135955451412450959185861923751210234097686806813567331881727053038363985790419703343078287289987727271) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_3af39e5a644ffb8a
  have hInt47 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (397684717149353350461945246523401851085662804339499217368177791247101368896368305528799712270055949725464311629886479947970132980148386266341294410633375601644034899030853 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (397684717149353350461945246523401851085662804339499217368177791247101368896368305528799712270055949725464311629886479947970132980148386266341294410633375601644034899030853 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G017082P03AtanShifted.hi) = q11EdgeS004G017082P03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (1988423585748403774837320564989130958685299115077861202317272126287284135955451412450959185861923751210234097686806813567331881727053038363985790419703343078287289987727271 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (1988423585748403774837320564989130958685299115077861202317272126287284135955451412450959185861923751210234097686806813567331881727053038363985790419703343078287289987727271 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G017082P03AtanShifted.lo) = q11EdgeS004G017082P03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G017082P03AtanValue_exact : atanI q11EdgeS004G017082P03AtanArgument = q11EdgeS004G017082P03AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G017082P03AtanArgument q11EdgeS004G017082P03AtanMagnitude q11EdgeS004G017082P03AtanPositive q11EdgeS004G017082P03AtanValue
    q11EdgeS004G017082P03AtanMagnitude_exact q11EdgeS004G017082P03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G017082P03AtanArgument = N3.frac (43653445619849087453) (21959104121875000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (21959104121875000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21959104121874999999 rfl
  have hInt7 : (0 : Int) * 21959104121875000000 ≤ (43653445619849087453 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 43653445619849087453 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G017082P03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G017082P03AtanPositive.lo = N3.frac (397684717149353350461945246523401851085662804339499217368177791247101368896368305528799712270055949725464311629886479947970132980148386266341294410633375601644034899030853) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_754e06a574a80f9b
  have hBridge10 : q11EdgeS004G017082P03AtanPositive.hi = N3.frac (1988423585748403774837320564989130958685299115077861202317272126287284135955451412450959185861923751210234097686806813567331881727053038363985790419703343078287289987727271) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_3af39e5a644ffb8a
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1214658665563 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) ≤ (397684717149353350461945246523401851085662804339499217368177791247101368896368305528799712270055949725464311629886479947970132980148386266341294410633375601644034899030853 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 51626341576725885717047999726112778342484898661302079680057309938570096057285746359496633837843770966177055247180610896250817907034067896566113652698553553964986875772928 rfl
  have hInt13 : (397684717149353350461945246523401851085662804339499217368177791247101368896368305528799712270055949725464311629886479947970132980148386266341294410633375601644034899030853 : Int) * 1099511627776 < ((1214658665563 : Int)+1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 308358716852672821643167161146932152838175845879737601575496546692021571079063290077800488498143418386512619280470618104262344498018196581185799250776646446035013124227071 rfl
  have hBridge14 : (rdn q11EdgeS004G017082P03AtanPositive.lo) = N3.frac (1214658665563) 1099511627776 := root129_rdn_cert (1214658665563 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1214658665565 : Int)-1) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) < (1988423585748403774837320564989130958685299115077861202317272126287284135955451412450959185861923751210234097686806813567331881727053038363985790419703343078287289987727271 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 258131719757862155647669505130660100621731205245580980843181216521102335509811341546219903275397657847936640225362064241214235959902929784313120196576816577758799956279295 rfl
  have hInt17 : (1988423585748403774837320564989130958685299115077861202317272126287284135955451412450959185861923751210234097686806813567331881727053038363985790419703343078287289987727271 : Int) * 1099511627776 ≤ (1214658665565 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1541793572389131381153406299234564555281572517459617425434588066631856000171933840640265708404538288915511732412894080761351576065358392604446444320799183422241200043720704 rfl
  have hBridge18 : (rup q11EdgeS004G017082P03AtanPositive.hi) = N3.frac (1214658665565) 1099511627776 := root129_rup_cert (1214658665565 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G017082P03AtanValue.lo = N3.frac (1214658665563) (1099511627776) := rfl
  have hBridge20 : q11EdgeS004G017082P03AtanValue.hi = N3.frac (1214658665565) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1214658665563 : Int) * 1099511627776 = (1214658665563 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G017082P03AtanPositive.lo) = q11EdgeS004G017082P03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1214658665565 : Int) * 1099511627776 = (1214658665565 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G017082P03AtanPositive.hi) = q11EdgeS004G017082P03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G017082P03 : EV := ⟨⟨((11753621459 : Rat) / 137438953472), ((47014486483 : Rat) / 549755813888)⟩, ⟨((1104395575209 : Rat) / 2199023255552), ((1104395576959 : Rat) / 2199023255552)⟩, ⟨((1214658665563 : Rat) / 1099511627776), ((1214658665565 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS004G017082P03AtU_exact : edge q11EdgeS004G017082P03U q11EdgeS004G017082Y = q11EdgeS004G017082P03 := by
  refine q11Edge082_exact q11EdgeS004G017082P03U q11EdgeS004G017082Y q11EdgeS004G017082P03LogArgument q11EdgeS004G017082P03AtanArgument q11EdgeS004G017082P03LogValue q11EdgeS004G017082P03AtanValue q11EdgeS004G017082P03
    q11EdgeS004G017082P03LogArgument_exact q11EdgeS004G017082P03AtanArgument_exact q11EdgeS004G017082P03LogValue_exact q11EdgeS004G017082P03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G017082P03U = N3.frac (130960336859547262359) (88717799458788361250) := rfl
  have hBridge5 : q11EdgeS004G017082Y = N3.frac (52701849892500000) (70974239567030689) := rfl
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
  have hInt17 : 0 < (88717799458788361250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 88717799458788361249 rfl
  have hInt18 : (0 : Int) * 88717799458788361250 ≤ (130960336859547262359 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 130960336859547262359 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G017082P03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (70974239567030689 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 70974239567030688 rfl
  have hInt22 : (0 : Int) * 70974239567030689 ≤ (52701849892500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 52701849892500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G017082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G017082P03LogValue.lo = N3.frac (1104395575209) (1099511627776) := rfl
  have hBridge25 : q11EdgeS004G017082P03LogValue.hi = N3.frac (1104395576959) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1104395575209 : Int) * (2199023255552 : Int) = (1104395575209 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G017082P03LogValue.lo) = N3.frac (1104395575209) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1104395576959 : Int) * (2199023255552 : Int) = (1104395576959 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G017082P03LogValue.hi) = N3.frac (1104395576959) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G017082P03AtanValue.lo = N3.frac (1214658665563) (1099511627776) := rfl
  have hBridge37 : q11EdgeS004G017082P03AtanValue.hi = N3.frac (1214658665565) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1104395575209 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1094627680343 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G017082P03LogValue.lo) - (1 : Rat)) = N3.frac (-1094627680343) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (88717799458788361250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (195092504191274245813342044160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (130960336859547262359 : Int) * (-1094627680343 : Int) * (195092504191274245813342044160000 : Int) = (-143352809753504101189208208109137 : Int) * 88717799458788361250 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS004G017082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G017082P03LogValue.lo) - (1 : Rat))) = N3.frac (-143352809753504101189208208109137) (195092504191274245813342044160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (70974239567030689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2438656302390928072666775552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (52701849892500000 : Int) * (1214658665563 : Int) * (2438656302390928072666775552 : Int) = (2000461208222674531311796875 : Int) * 70974239567030689 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS004G017082Y * q11EdgeS004G017082P03AtanValue.lo) = N3.frac (2000461208222674531311796875) (2438656302390928072666775552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (195092504191274245813342044160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2438656302390928072666775552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (195092504191274245813342044160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-143352809753504101189208208109137 : Int) * 2438656302390928072666775552 + (2000461208222674531311796875 : Int) * 195092504191274245813342044160000) * (195092504191274245813342044160000 : Int) = (16684086904309861315735541890863 : Int) * 195092504191274245813342044160000 * 2438656302390928072666775552 := rfl
  have hBridge57 : ((q11EdgeS004G017082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G017082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS004G017082Y * q11EdgeS004G017082P03AtanValue.lo)) = N3.frac (16684086904309861315735541890863) (195092504191274245813342044160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1104395576959 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1094627678593 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G017082P03LogValue.hi) - (1 : Rat)) = N3.frac (-1094627678593) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (88717799458788361250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (195092504191274245813342044160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (130960336859547262359 : Int) * (-1094627678593 : Int) * (195092504191274245813342044160000 : Int) = (-143352809524323511685000498980887 : Int) * 88717799458788361250 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS004G017082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G017082P03LogValue.hi) - (1 : Rat))) = N3.frac (-143352809524323511685000498980887) (195092504191274245813342044160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (70974239567030689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2438656302390928072666775552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (52701849892500000 : Int) * (1214658665565 : Int) * (2438656302390928072666775552 : Int) = (2000461208225968396930078125 : Int) * 70974239567030689 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS004G017082Y * q11EdgeS004G017082P03AtanValue.hi) = N3.frac (2000461208225968396930078125) (2438656302390928072666775552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (195092504191274245813342044160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2438656302390928072666775552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (195092504191274245813342044160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-143352809524323511685000498980887 : Int) * 2438656302390928072666775552 + (2000461208225968396930078125 : Int) * 195092504191274245813342044160000) * (195092504191274245813342044160000 : Int) = (16684087133753960069405751019113 : Int) * 195092504191274245813342044160000 * 2438656302390928072666775552 := rfl
  have hBridge77 : ((q11EdgeS004G017082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G017082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS004G017082Y * q11EdgeS004G017082P03AtanValue.hi)) = N3.frac (16684087133753960069405751019113) (195092504191274245813342044160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (195092504191274245813342044160000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (94028971672 : Int) * 195092504191274245813342044160000 ≤ (16684086904309861315735541890863 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 93113035987295077193001035890688 rfl
  have hInt80 : (16684086904309861315735541890863 : Int) * 1099511627776 < ((94028971672 : Int)+1) * 195092504191274245813342044160000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 101979468203979168620341008269311 rfl
  have hBridge81 : (rdn ((q11EdgeS004G017082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G017082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS004G017082Y * q11EdgeS004G017082P03AtanValue.lo))) = N3.frac (94028971672) 1099511627776 := root129_rdn_cert (94028971672 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (195092504191274245813342044160000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((94028972966 : Int)-1) * 195092504191274245813342044160000 < (16684087133753960069405751019113 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 114959620914919733422229383282687 rfl
  have hInt84 : (16684087133753960069405751019113 : Int) * 1099511627776 ≤ (94028972966 : Int) * 195092504191274245813342044160000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 80132883276354512391112660877312 rfl
  have hBridge85 : (rup ((q11EdgeS004G017082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G017082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS004G017082Y * q11EdgeS004G017082P03AtanValue.hi))) = N3.frac (94028972966) 1099511627776 := root129_rup_cert (94028972966 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G017082P03.g.lo = N3.frac (11753621459) (137438953472) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (94028971672 : Int) * 137438953472 = (11753621459 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G017082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G017082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS004G017082Y * q11EdgeS004G017082P03AtanValue.lo))) = q11EdgeS004G017082P03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G017082P03.g.hi = N3.frac (47014486483) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (94028972966 : Int) * 549755813888 = (47014486483 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G017082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G017082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS004G017082Y * q11EdgeS004G017082P03AtanValue.hi))) = q11EdgeS004G017082P03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G017082P03.l.lo = N3.frac (1104395575209) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1104395575209 : Int) * 2199023255552 = (1104395575209 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G017082P03LogValue.lo) = q11EdgeS004G017082P03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G017082P03.l.hi = N3.frac (1104395576959) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1104395576959 : Int) * 2199023255552 = (1104395576959 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G017082P03LogValue.hi) = q11EdgeS004G017082P03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G017082P03.a.lo = N3.frac (1214658665563) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1214658665563 : Int) * 1099511627776 = (1214658665563 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS004G017082P03AtanValue.lo = q11EdgeS004G017082P03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G017082P03.a.hi = N3.frac (1214658665565) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1214658665565 : Int) * 1099511627776 = (1214658665565 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS004G017082P03AtanValue.hi = q11EdgeS004G017082P03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G017082P03_exact : edge (q11EdgeS004G017082X - pinnedEdge 3) q11EdgeS004G017082Y = q11EdgeS004G017082P03 := by
  rw [q11EdgeS004G017082P03U_exact]
  exact q11EdgeS004G017082P03AtU_exact

end Li2Lean.P0.Q11Data
end
