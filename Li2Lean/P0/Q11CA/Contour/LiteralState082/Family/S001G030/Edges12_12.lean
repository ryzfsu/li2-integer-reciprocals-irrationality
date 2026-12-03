/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S001G030.Coordinates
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
def q11EdgeS001G030082F03U : Rat := ((1183242700714408727061 : Rat) / 200585915790318445000)
def q11EdgeS001G030082F03LogArgument : Rat := ((1400677808993129614217721238700918393697721 : Rat) / 40234709613440722488007594507218025000000)
def q11EdgeS001G030082F03AtanArgument : Rat := ((1183242700714408727061 : Rat) / 24789517930000000000)
theorem q11EdgeS001G030082F03U_exact : q11EdgeS001G030082X + frequencyEdge 3 = q11EdgeS001G030082F03U := by
  have hBridge1 : q11EdgeS001G030082X = N3.frac (481191995448294169561) (200585915790318445000) := rfl
  have hBridge2 : frequencyEdge 3 = N3.frac (7) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200585915790318445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (200585915790318445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((481191995448294169561 : Int) * 2 + (7 : Int) * 200585915790318445000) * (200585915790318445000 : Int) = (1183242700714408727061 : Int) * 200585915790318445000 * 2 := rfl
  have hBridge7 : (q11EdgeS001G030082X + frequencyEdge 3) = N3.frac (1183242700714408727061) (200585915790318445000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G030082F03U = N3.frac (1183242700714408727061) (200585915790318445000) := rfl
  have hInt9 : (200585915790318445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (200585915790318445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1183242700714408727061 : Int) * 200585915790318445000 = (1183242700714408727061 : Int) * 200585915790318445000 := rfl
  have hBridge12 : (q11EdgeS001G030082X + frequencyEdge 3) = q11EdgeS001G030082F03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G030082F03LogArgument_exact : q11EdgeS001G030082F03U ^ 2 + q11EdgeS001G030082Y ^ 2 = q11EdgeS001G030082F03LogArgument := by
  have hBridge1 : q11EdgeS001G030082F03U = N3.frac (1183242700714408727061) (200585915790318445000) := rfl
  have hInt2 : (200585915790318445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (200585915790318445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (40234709613440722488007594507218025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1183242700714408727061 : Int) * (1183242700714408727061 : Int) * (40234709613440722488007594507218025000000 : Int) = (1400063288793927822732821238700918393697721 : Int) * 200585915790318445000 * 200585915790318445000 := rfl
  have hBridge6 : (q11EdgeS001G030082F03U * q11EdgeS001G030082F03U) = N3.frac (1400063288793927822732821238700918393697721) (40234709613440722488007594507218025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G030082F03U ^ 2) = (q11EdgeS001G030082F03U * q11EdgeS001G030082F03U) := pow_two q11EdgeS001G030082F03U
  have hBridge8 : (q11EdgeS001G030082F03U ^ 2) = N3.frac (1400063288793927822732821238700918393697721) (40234709613440722488007594507218025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G030082Y = N3.frac (4957903586000000) (40117183158063689) := rfl
  have hInt10 : (40117183158063689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (40117183158063689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1609388384537628899520303780288721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4957903586000000 : Int) * (4957903586000000 : Int) * (1609388384537628899520303780288721 : Int) = (24580807968071659396000000000000 : Int) * 40117183158063689 * 40117183158063689 := rfl
  have hBridge14 : (q11EdgeS001G030082Y * q11EdgeS001G030082Y) = N3.frac (24580807968071659396000000000000) (1609388384537628899520303780288721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G030082Y ^ 2) = (q11EdgeS001G030082Y * q11EdgeS001G030082Y) := pow_two q11EdgeS001G030082Y
  have hBridge16 : (q11EdgeS001G030082Y ^ 2) = N3.frac (24580807968071659396000000000000) (1609388384537628899520303780288721) := hBridge15.trans hBridge14
  have hInt17 : (40234709613440722488007594507218025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1609388384537628899520303780288721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (40234709613440722488007594507218025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((1400063288793927822732821238700918393697721 : Int) * 1609388384537628899520303780288721 + (24580807968071659396000000000000 : Int) * 40234709613440722488007594507218025000000) * (40234709613440722488007594507218025000000 : Int) = (1400677808993129614217721238700918393697721 : Int) * 40234709613440722488007594507218025000000 * 1609388384537628899520303780288721 := rfl
  have hBridge21 : ((q11EdgeS001G030082F03U ^ 2) + (q11EdgeS001G030082Y ^ 2)) = N3.frac (1400677808993129614217721238700918393697721) (40234709613440722488007594507218025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G030082F03LogArgument = N3.frac (1400677808993129614217721238700918393697721) (40234709613440722488007594507218025000000) := rfl
  have hInt23 : (40234709613440722488007594507218025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (40234709613440722488007594507218025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1400677808993129614217721238700918393697721 : Int) * 40234709613440722488007594507218025000000 = (1400677808993129614217721238700918393697721 : Int) * 40234709613440722488007594507218025000000 := rfl
  have hBridge26 : ((q11EdgeS001G030082F03U ^ 2) + (q11EdgeS001G030082Y ^ 2)) = q11EdgeS001G030082F03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G030082F03AtanArgument_exact : q11EdgeS001G030082F03U / q11EdgeS001G030082Y = q11EdgeS001G030082F03AtanArgument := by
  have hBridge1 : q11EdgeS001G030082F03U = N3.frac (1183242700714408727061) (200585915790318445000) := rfl
  have hBridge2 : q11EdgeS001G030082Y = N3.frac (4957903586000000) (40117183158063689) := rfl
  have hInt3 : (200585915790318445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (40117183158063689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (24789517930000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4957903586000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1183242700714408727061 : Int) * 40117183158063689 * (24789517930000000000 : Int) = (1183242700714408727061 : Int) * 200585915790318445000 * (4957903586000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G030082F03U / q11EdgeS001G030082Y) = N3.frac (1183242700714408727061) (24789517930000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G030082F03AtanArgument = N3.frac (1183242700714408727061) (24789517930000000000) := rfl
  have hInt10 : (24789517930000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (24789517930000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1183242700714408727061 : Int) * 24789517930000000000 = (1183242700714408727061 : Int) * 24789517930000000000 := rfl
  have hBridge13 : (q11EdgeS001G030082F03U / q11EdgeS001G030082Y) = q11EdgeS001G030082F03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G030082F03LogK : Int := 5
def q11EdgeS001G030082F03LogDown : Rat := ((1196154353225 : Rat) / 1099511627776)
def q11EdgeS001G030082F03LogUp : Rat := ((598077176613 : Rat) / 549755813888)
def q11EdgeS001G030082F03LogY : Rat := ((96642725449 : Rat) / 2295665981001)
theorem q11EdgeS001G030082F03LogK_exact : logRed q11EdgeS001G030082F03LogArgument = q11EdgeS001G030082F03LogK := by
  have hBridge1 : q11EdgeS001G030082F03LogArgument = N3.frac (1400677808993129614217721238700918393697721) (40234709613440722488007594507218025000000) := rfl
  have hInt2 : (40234709613440722488007594507218025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-17001817254751183800507311152849149787319 : Int) * 1400677808993129614217721238700918393697721 + (591878712934247110738500341666417601062685 : Int) * 40234709613440722488007594507218025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G030082F03LogArgument.num = (1400677808993129614217721238700918393697721 : Int) ∧ q11EdgeS001G030082F03LogArgument.den = (40234709613440722488007594507218025000000 : Nat) := N3.canonical hInt2 (-17001817254751183800507311152849149787319) (591878712934247110738500341666417601062685) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 140 ≤ 1400677808993129614217721238700918393697721 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (1400677808993129614217721238700918393697721 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 1400677808993129614217721238700918393697721 = 140 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 134 ≤ 40234709613440722488007594507218025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (40234709613440722488007594507218025000000 : Nat) < 2 ^ (134 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 40234709613440722488007594507218025000000 = 134 := N3.log2 hInt8 hInt9
  have hBridge11 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt12 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt13 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge14 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (6 : Int) = (64 : Rat) := hBridge14
  have hBridge16 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge15.trans hBridge11
  have hInt17 : (40234709613440722488007594507218025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2575021415260206239232486048461953600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1400677808993129614217721238700918393697721 : Int) * 1 * (2575021415260206239232486048461953600000000 : Int) = (1400677808993129614217721238700918393697721 : Int) * 40234709613440722488007594507218025000000 * (64 : Int) := rfl
  have hBridge22 : (q11EdgeS001G030082F03LogArgument / pow2z (6 : Int)) = N3.frac (1400677808993129614217721238700918393697721) (2575021415260206239232486048461953600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (2575021415260206239232486048461953600000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2575021415260206239232486048461953599999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (1400677808993129614217721238700918393697721 : Int) * 3 ≤ (4 : Int) * 2575021415260206239232486048461953600000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6098052234061436114276780477745059218906837 rfl
  have hBridge42 : (q11EdgeS001G030082F03LogArgument / pow2z (6 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (2575021415260206239232486048461953600000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2575021415260206239232486048461953599999999 rfl
  have hInt44 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt45 : (1400677808993129614217721238700918393697721 : Int) * 3 < (2 : Int) * 2575021415260206239232486048461953600000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 948009403541023635811808380821152018906836 rfl
  have hBridge46 : (q11EdgeS001G030082F03LogArgument / pow2z (6 : Int)) < ((2 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge38] using N3.lt hInt43 hInt44 hInt45
  have hInt47 : (140 : Int) - 134 = 6 := rfl
  have he : (Nat.log2 q11EdgeS001G030082F03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G030082F03LogArgument.den : Int) = 6 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1400677808993129614217721238700918393697721 : Int) - (Nat.log2 40234709613440722488007594507218025000000 : Int)) = 6
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_lower q11EdgeS001G030082F03LogArgument 6 he hBridge42 hBridge46
theorem q11EdgeS001G030082F03LogDown_exact : rdn (q11EdgeS001G030082F03LogArgument / pow2z q11EdgeS001G030082F03LogK) = q11EdgeS001G030082F03LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G030082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS001G030082F03LogK]
  have hBridge8 : pow2z q11EdgeS001G030082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G030082F03LogArgument = N3.frac (1400677808993129614217721238700918393697721) (40234709613440722488007594507218025000000) := rfl
  have hInt10 : (40234709613440722488007594507218025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1287510707630103119616243024230976800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1400677808993129614217721238700918393697721 : Int) * 1 * (1287510707630103119616243024230976800000000 : Int) = (1400677808993129614217721238700918393697721 : Int) * 40234709613440722488007594507218025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS001G030082F03LogArgument / pow2z q11EdgeS001G030082F03LogK) = N3.frac (1400677808993129614217721238700918393697721) (1287510707630103119616243024230976800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1287510707630103119616243024230976800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1196154353225 : Int) * 1287510707630103119616243024230976800000000 ≤ (1400677808993129614217721238700918393697721 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 209084144455607176031773466740256411498496 rfl
  have hInt18 : (1400677808993129614217721238700918393697721 : Int) * 1099511627776 < ((1196154353225 : Int)+1) * 1287510707630103119616243024230976800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1078426563174495943584469557490720388501503 rfl
  have hBridge19 : (rdn (q11EdgeS001G030082F03LogArgument / pow2z q11EdgeS001G030082F03LogK)) = N3.frac (1196154353225) 1099511627776 := root129_rdn_cert (1196154353225 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G030082F03LogDown = N3.frac (1196154353225) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1196154353225 : Int) * 1099511627776 = (1196154353225 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G030082F03LogArgument / pow2z q11EdgeS001G030082F03LogK)) = q11EdgeS001G030082F03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G030082F03LogUp_exact : rup (q11EdgeS001G030082F03LogArgument / pow2z q11EdgeS001G030082F03LogK) = q11EdgeS001G030082F03LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G030082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS001G030082F03LogK]
  have hBridge8 : pow2z q11EdgeS001G030082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G030082F03LogArgument = N3.frac (1400677808993129614217721238700918393697721) (40234709613440722488007594507218025000000) := rfl
  have hInt10 : (40234709613440722488007594507218025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1287510707630103119616243024230976800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1400677808993129614217721238700918393697721 : Int) * 1 * (1287510707630103119616243024230976800000000 : Int) = (1400677808993129614217721238700918393697721 : Int) * 40234709613440722488007594507218025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS001G030082F03LogArgument / pow2z q11EdgeS001G030082F03LogK) = N3.frac (1400677808993129614217721238700918393697721) (1287510707630103119616243024230976800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1287510707630103119616243024230976800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1196154353226 : Int)-1) * 1287510707630103119616243024230976800000000 < (1400677808993129614217721238700918393697721 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 209084144455607176031773466740256411498495 rfl
  have hInt18 : (1400677808993129614217721238700918393697721 : Int) * 1099511627776 ≤ (1196154353226 : Int) * 1287510707630103119616243024230976800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1078426563174495943584469557490720388501504 rfl
  have hBridge19 : (rup (q11EdgeS001G030082F03LogArgument / pow2z q11EdgeS001G030082F03LogK)) = N3.frac (1196154353226) 1099511627776 := root129_rup_cert (1196154353226 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G030082F03LogUp = N3.frac (598077176613) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1196154353226 : Int) * 549755813888 = (598077176613 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G030082F03LogArgument / pow2z q11EdgeS001G030082F03LogK)) = q11EdgeS001G030082F03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G030082F03LogY_exact : logCoordinate q11EdgeS001G030082F03LogDown = q11EdgeS001G030082F03LogY := by
  have hBridge1 : q11EdgeS001G030082F03LogDown = N3.frac (1196154353225) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1196154353225 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (96642725449 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS001G030082F03LogDown - (1 : Rat)) = N3.frac (96642725449) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1196154353225 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2295665981001 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS001G030082F03LogDown + (1 : Rat)) = N3.frac (2295665981001) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2295665981001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2295665981001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (96642725449 : Int) * 1099511627776 * (2295665981001 : Int) = (96642725449 : Int) * 1099511627776 * (2295665981001 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G030082F03LogDown - (1 : Rat)) / (q11EdgeS001G030082F03LogDown + (1 : Rat))) = N3.frac (96642725449) (2295665981001) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G030082F03LogDown = ((q11EdgeS001G030082F03LogDown - (1 : Rat)) / (q11EdgeS001G030082F03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G030082F03LogDown = N3.frac (96642725449) (2295665981001) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G030082F03LogY = N3.frac (96642725449) (2295665981001) := rfl
  have hInt23 : (2295665981001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2295665981001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (96642725449 : Int) * 2295665981001 = (96642725449 : Int) * 2295665981001 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G030082F03LogDown = q11EdgeS001G030082F03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G030082F03LogH0 : Rat := ((1566045836836437548093703487061927364596069693518721591078260275595322143995423887653937501937288890656578626499451015496600012 : Rat) / 1565120266252571648331319584518711771046206869006160727156438447354580339831624715488341366752851803133137204964397668351850385)
def q11EdgeS001G030082F03LogH1 : Rat := ((99099441144132159669338791259095524091260237504198724080727454177211712644902953706017160525507716427 : Rat) / 296982130116620137937835323954194422520273096866967665413540694516153216980366236346540884262801480385)
def q11EdgeS001G030082F03LogH2 : Rat := ((11284779872781473193150192842305919062603993628288545917736480519871784398432 : Rat) / 56352465373016937778344531797385914751093441489270755469898658862073191110385)
def q11EdgeS001G030082F03LogH3 : Rat := ((305933170277248300024997565006990911071285780811671 : Rat) / 2138580090573170496484454685738320379095363904148077)
def q11EdgeS001G030082F03LogH4 : Rat := ((6450551511890890861427380 : Rat) / 57970905259578120622582011)
def q11EdgeS001G030082F03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G030082F03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G030082F03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G030082F03LogP1 : Rat := ((9339816382210792251601 : Rat) / 5270082296325283692962001)
def q11EdgeS001G030082F03LogP2 : Rat := ((87232170053413091773447804428499019287063201 : Rat) / 27773767410041175279018892022575589338900829924001)
def q11EdgeS001G030082F03LogP3 : Rat := ((814732450920665275096517506473123200890580052657499159909580434801 : Rat) / 146370039929914124099596186486716661691151796076027936285451061979410886001)
def q11EdgeS001G030082F03LogP4 : Rat := ((7609451492227579806466959096865916112165500297199330906605348375296169121404919368366401 : Rat) / 771382156147065293345026815465440058494215836018097832242962842899099264884068146354651647435848001)
def q11EdgeS001G030082F03LogP5 : Rat := ((71070879706745508962147735013148298290681025090685129396550826400522254489477899426388237516276990399946858001 : Rat) / 4065247444811874411250180739009640963756381477938079810795944019102806077484739520748938614942472215930226506401032904810001)
def q11EdgeS001G030082F03LogP6 : Rat := ((663788966583194251266243937802023307514949069214948240016247476348462828936602091955675041029647029528318402980360232090776211909601 : Rat) / 21424188589084655086957745600543158538358313241296916567589452130085060958098118189235698749713006145095629309172492694348122959116677739263817772001)
theorem q11EdgeS001G030082F03LogH6_exact : hsum (q11EdgeS001G030082F03LogY ^ 2) 6 0 = q11EdgeS001G030082F03LogH6 := by
  have hBridge1 : q11EdgeS001G030082F03LogY = N3.frac (96642725449) (2295665981001) := rfl
  have hInt2 : (2295665981001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2295665981001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5270082296325283692962001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (96642725449 : Int) * (96642725449 : Int) * (5270082296325283692962001 : Int) = (9339816382210792251601 : Int) * 2295665981001 * 2295665981001 := rfl
  have hBridge6 : (q11EdgeS001G030082F03LogY * q11EdgeS001G030082F03LogY) = N3.frac (9339816382210792251601) (5270082296325283692962001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G030082F03LogY ^ 2) = (q11EdgeS001G030082F03LogY * q11EdgeS001G030082F03LogY) := pow_two q11EdgeS001G030082F03LogY
  have hBridge8 : (q11EdgeS001G030082F03LogY ^ 2) = N3.frac (9339816382210792251601) (5270082296325283692962001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G030082F03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G030082F03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G030082F03LogH5_exact : hsum (q11EdgeS001G030082F03LogY ^ 2) 5 1 = q11EdgeS001G030082F03LogH5 := by
  have hBridge1 : q11EdgeS001G030082F03LogY = N3.frac (96642725449) (2295665981001) := rfl
  have hInt2 : (2295665981001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2295665981001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5270082296325283692962001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (96642725449 : Int) * (96642725449 : Int) * (5270082296325283692962001 : Int) = (9339816382210792251601 : Int) * 2295665981001 * 2295665981001 := rfl
  have hBridge6 : (q11EdgeS001G030082F03LogY * q11EdgeS001G030082F03LogY) = N3.frac (9339816382210792251601) (5270082296325283692962001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G030082F03LogY ^ 2) = (q11EdgeS001G030082F03LogY * q11EdgeS001G030082F03LogY) := pow_two q11EdgeS001G030082F03LogY
  have hBridge8 : (q11EdgeS001G030082F03LogY ^ 2) = N3.frac (9339816382210792251601) (5270082296325283692962001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G030082F03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G030082F03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5270082296325283692962001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9339816382210792251601 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5270082296325283692962001 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G030082F03LogY ^ 2) * q11EdgeS001G030082F03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G030082F03LogY ^ 2) * q11EdgeS001G030082F03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G030082F03LogY ^ 2) * q11EdgeS001G030082F03LogH6)) = q11EdgeS001G030082F03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G030082F03LogY ^ 2) 5 0 q11EdgeS001G030082F03LogH6 q11EdgeS001G030082F03LogH5 q11EdgeS001G030082F03LogH6_exact hBridge32
theorem q11EdgeS001G030082F03LogH4_exact : hsum (q11EdgeS001G030082F03LogY ^ 2) 4 2 = q11EdgeS001G030082F03LogH4 := by
  have hBridge1 : q11EdgeS001G030082F03LogY = N3.frac (96642725449) (2295665981001) := rfl
  have hInt2 : (2295665981001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2295665981001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5270082296325283692962001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (96642725449 : Int) * (96642725449 : Int) * (5270082296325283692962001 : Int) = (9339816382210792251601 : Int) * 2295665981001 * 2295665981001 := rfl
  have hBridge6 : (q11EdgeS001G030082F03LogY * q11EdgeS001G030082F03LogY) = N3.frac (9339816382210792251601) (5270082296325283692962001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G030082F03LogY ^ 2) = (q11EdgeS001G030082F03LogY * q11EdgeS001G030082F03LogY) := pow_two q11EdgeS001G030082F03LogY
  have hBridge8 : (q11EdgeS001G030082F03LogY ^ 2) = N3.frac (9339816382210792251601) (5270082296325283692962001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G030082F03LogH4 = N3.frac (6450551511890890861427380) (57970905259578120622582011) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G030082F03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5270082296325283692962001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (57970905259578120622582011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9339816382210792251601 : Int) * (1 : Int) * (57970905259578120622582011 : Int) = (9339816382210792251601 : Int) * 5270082296325283692962001 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G030082F03LogY ^ 2) * q11EdgeS001G030082F03LogH5) = N3.frac (9339816382210792251601) (57970905259578120622582011) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (57970905259578120622582011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (57970905259578120622582011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 57970905259578120622582011 + (9339816382210792251601 : Int) * 9) * (57970905259578120622582011 : Int) = (6450551511890890861427380 : Int) * 9 * 57970905259578120622582011 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G030082F03LogY ^ 2) * q11EdgeS001G030082F03LogH5)) = N3.frac (6450551511890890861427380) (57970905259578120622582011) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (57970905259578120622582011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (57970905259578120622582011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (6450551511890890861427380 : Int) * 57970905259578120622582011 = (6450551511890890861427380 : Int) * 57970905259578120622582011 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G030082F03LogY ^ 2) * q11EdgeS001G030082F03LogH5)) = q11EdgeS001G030082F03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G030082F03LogY ^ 2) 4 1 q11EdgeS001G030082F03LogH5 q11EdgeS001G030082F03LogH4 q11EdgeS001G030082F03LogH5_exact hBridge32
theorem q11EdgeS001G030082F03LogH3_exact : hsum (q11EdgeS001G030082F03LogY ^ 2) 3 3 = q11EdgeS001G030082F03LogH3 := by
  have hBridge1 : q11EdgeS001G030082F03LogY = N3.frac (96642725449) (2295665981001) := rfl
  have hInt2 : (2295665981001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2295665981001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5270082296325283692962001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (96642725449 : Int) * (96642725449 : Int) * (5270082296325283692962001 : Int) = (9339816382210792251601 : Int) * 2295665981001 * 2295665981001 := rfl
  have hBridge6 : (q11EdgeS001G030082F03LogY * q11EdgeS001G030082F03LogY) = N3.frac (9339816382210792251601) (5270082296325283692962001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G030082F03LogY ^ 2) = (q11EdgeS001G030082F03LogY * q11EdgeS001G030082F03LogY) := pow_two q11EdgeS001G030082F03LogY
  have hBridge8 : (q11EdgeS001G030082F03LogY ^ 2) = N3.frac (9339816382210792251601) (5270082296325283692962001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G030082F03LogH3 = N3.frac (305933170277248300024997565006990911071285780811671) (2138580090573170496484454685738320379095363904148077) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G030082F03LogH4 = N3.frac (6450551511890890861427380) (57970905259578120622582011) := rfl
  have hInt19 : (5270082296325283692962001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (57970905259578120622582011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (305511441510452928069207812248331482727909129164011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9339816382210792251601 : Int) * (6450551511890890861427380 : Int) * (305511441510452928069207812248331482727909129164011 : Int) = (60246966685053136541393251237061191910950235380 : Int) * 5270082296325283692962001 * 57970905259578120622582011 := rfl
  have hBridge23 : ((q11EdgeS001G030082F03LogY ^ 2) * q11EdgeS001G030082F03LogH4) = N3.frac (60246966685053136541393251237061191910950235380) (305511441510452928069207812248331482727909129164011) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (305511441510452928069207812248331482727909129164011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2138580090573170496484454685738320379095363904148077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 305511441510452928069207812248331482727909129164011 + (60246966685053136541393251237061191910950235380 : Int) * 7) * (2138580090573170496484454685738320379095363904148077 : Int) = (305933170277248300024997565006990911071285780811671 : Int) * 7 * 305511441510452928069207812248331482727909129164011 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G030082F03LogY ^ 2) * q11EdgeS001G030082F03LogH4)) = N3.frac (305933170277248300024997565006990911071285780811671) (2138580090573170496484454685738320379095363904148077) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2138580090573170496484454685738320379095363904148077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2138580090573170496484454685738320379095363904148077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (305933170277248300024997565006990911071285780811671 : Int) * 2138580090573170496484454685738320379095363904148077 = (305933170277248300024997565006990911071285780811671 : Int) * 2138580090573170496484454685738320379095363904148077 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G030082F03LogY ^ 2) * q11EdgeS001G030082F03LogH4)) = q11EdgeS001G030082F03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G030082F03LogY ^ 2) 3 2 q11EdgeS001G030082F03LogH4 q11EdgeS001G030082F03LogH3 q11EdgeS001G030082F03LogH4_exact hBridge32
theorem q11EdgeS001G030082F03LogH2_exact : hsum (q11EdgeS001G030082F03LogY ^ 2) 2 4 = q11EdgeS001G030082F03LogH2 := by
  have hBridge1 : q11EdgeS001G030082F03LogY = N3.frac (96642725449) (2295665981001) := rfl
  have hInt2 : (2295665981001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2295665981001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5270082296325283692962001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (96642725449 : Int) * (96642725449 : Int) * (5270082296325283692962001 : Int) = (9339816382210792251601 : Int) * 2295665981001 * 2295665981001 := rfl
  have hBridge6 : (q11EdgeS001G030082F03LogY * q11EdgeS001G030082F03LogY) = N3.frac (9339816382210792251601) (5270082296325283692962001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G030082F03LogY ^ 2) = (q11EdgeS001G030082F03LogY * q11EdgeS001G030082F03LogY) := pow_two q11EdgeS001G030082F03LogY
  have hBridge8 : (q11EdgeS001G030082F03LogY ^ 2) = N3.frac (9339816382210792251601) (5270082296325283692962001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G030082F03LogH2 = N3.frac (11284779872781473193150192842305919062603993628288545917736480519871784398432) (56352465373016937778344531797385914751093441489270755469898658862073191110385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G030082F03LogH3 = N3.frac (305933170277248300024997565006990911071285780811671) (2138580090573170496484454685738320379095363904148077) := rfl
  have hInt19 : (5270082296325283692962001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2138580090573170496484454685738320379095363904148077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (11270493074603387555668906359477182950218688297854151093979731772414638222077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9339816382210792251601 : Int) * (305933170277248300024997565006990911071285780811671 : Int) * (11270493074603387555668906359477182950218688297854151093979731772414638222077 : Int) = (2857359635617127496257296565747222477061066086878964751349749491429235271 : Int) * 5270082296325283692962001 * 2138580090573170496484454685738320379095363904148077 := rfl
  have hBridge23 : ((q11EdgeS001G030082F03LogY ^ 2) * q11EdgeS001G030082F03LogH3) = N3.frac (2857359635617127496257296565747222477061066086878964751349749491429235271) (11270493074603387555668906359477182950218688297854151093979731772414638222077) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (11270493074603387555668906359477182950218688297854151093979731772414638222077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (56352465373016937778344531797385914751093441489270755469898658862073191110385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 11270493074603387555668906359477182950218688297854151093979731772414638222077 + (2857359635617127496257296565747222477061066086878964751349749491429235271 : Int) * 5) * (56352465373016937778344531797385914751093441489270755469898658862073191110385 : Int) = (11284779872781473193150192842305919062603993628288545917736480519871784398432 : Int) * 5 * 11270493074603387555668906359477182950218688297854151093979731772414638222077 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G030082F03LogY ^ 2) * q11EdgeS001G030082F03LogH3)) = N3.frac (11284779872781473193150192842305919062603993628288545917736480519871784398432) (56352465373016937778344531797385914751093441489270755469898658862073191110385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (56352465373016937778344531797385914751093441489270755469898658862073191110385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (56352465373016937778344531797385914751093441489270755469898658862073191110385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11284779872781473193150192842305919062603993628288545917736480519871784398432 : Int) * 56352465373016937778344531797385914751093441489270755469898658862073191110385 = (11284779872781473193150192842305919062603993628288545917736480519871784398432 : Int) * 56352465373016937778344531797385914751093441489270755469898658862073191110385 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G030082F03LogY ^ 2) * q11EdgeS001G030082F03LogH3)) = q11EdgeS001G030082F03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G030082F03LogY ^ 2) 2 3 q11EdgeS001G030082F03LogH3 q11EdgeS001G030082F03LogH2 q11EdgeS001G030082F03LogH3_exact hBridge32
theorem q11EdgeS001G030082F03LogH1_exact : hsum (q11EdgeS001G030082F03LogY ^ 2) 1 5 = q11EdgeS001G030082F03LogH1 := by
  have hBridge1 : q11EdgeS001G030082F03LogY = N3.frac (96642725449) (2295665981001) := rfl
  have hInt2 : (2295665981001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2295665981001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5270082296325283692962001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (96642725449 : Int) * (96642725449 : Int) * (5270082296325283692962001 : Int) = (9339816382210792251601 : Int) * 2295665981001 * 2295665981001 := rfl
  have hBridge6 : (q11EdgeS001G030082F03LogY * q11EdgeS001G030082F03LogY) = N3.frac (9339816382210792251601) (5270082296325283692962001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G030082F03LogY ^ 2) = (q11EdgeS001G030082F03LogY * q11EdgeS001G030082F03LogY) := pow_two q11EdgeS001G030082F03LogY
  have hBridge8 : (q11EdgeS001G030082F03LogY ^ 2) = N3.frac (9339816382210792251601) (5270082296325283692962001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G030082F03LogH1 = N3.frac (99099441144132159669338791259095524091260237504198724080727454177211712644902953706017160525507716427) (296982130116620137937835323954194422520273096866967665413540694516153216980366236346540884262801480385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G030082F03LogH2 = N3.frac (11284779872781473193150192842305919062603993628288545917736480519871784398432) (56352465373016937778344531797385914751093441489270755469898658862073191110385) := rfl
  have hInt19 : (5270082296325283692962001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (56352465373016937778344531797385914751093441489270755469898658862073191110385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (296982130116620137937835323954194422520273096866967665413540694516153216980366236346540884262801480385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9339816382210792251601 : Int) * (11284779872781473193150192842305919062603993628288545917736480519871784398432 : Int) * (296982130116620137937835323954194422520273096866967665413540694516153216980366236346540884262801480385 : Int) = (105397771925447023393683274364049917835871881876168942880556005160640318114208257170199104573889632 : Int) * 5270082296325283692962001 * 56352465373016937778344531797385914751093441489270755469898658862073191110385 := rfl
  have hBridge23 : ((q11EdgeS001G030082F03LogY ^ 2) * q11EdgeS001G030082F03LogH2) = N3.frac (105397771925447023393683274364049917835871881876168942880556005160640318114208257170199104573889632) (296982130116620137937835323954194422520273096866967665413540694516153216980366236346540884262801480385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (296982130116620137937835323954194422520273096866967665413540694516153216980366236346540884262801480385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (296982130116620137937835323954194422520273096866967665413540694516153216980366236346540884262801480385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 296982130116620137937835323954194422520273096866967665413540694516153216980366236346540884262801480385 + (105397771925447023393683274364049917835871881876168942880556005160640318114208257170199104573889632 : Int) * 3) * (296982130116620137937835323954194422520273096866967665413540694516153216980366236346540884262801480385 : Int) = (99099441144132159669338791259095524091260237504198724080727454177211712644902953706017160525507716427 : Int) * 3 * 296982130116620137937835323954194422520273096866967665413540694516153216980366236346540884262801480385 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G030082F03LogY ^ 2) * q11EdgeS001G030082F03LogH2)) = N3.frac (99099441144132159669338791259095524091260237504198724080727454177211712644902953706017160525507716427) (296982130116620137937835323954194422520273096866967665413540694516153216980366236346540884262801480385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (296982130116620137937835323954194422520273096866967665413540694516153216980366236346540884262801480385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (296982130116620137937835323954194422520273096866967665413540694516153216980366236346540884262801480385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (99099441144132159669338791259095524091260237504198724080727454177211712644902953706017160525507716427 : Int) * 296982130116620137937835323954194422520273096866967665413540694516153216980366236346540884262801480385 = (99099441144132159669338791259095524091260237504198724080727454177211712644902953706017160525507716427 : Int) * 296982130116620137937835323954194422520273096866967665413540694516153216980366236346540884262801480385 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G030082F03LogY ^ 2) * q11EdgeS001G030082F03LogH2)) = q11EdgeS001G030082F03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G030082F03LogY ^ 2) 1 4 q11EdgeS001G030082F03LogH2 q11EdgeS001G030082F03LogH1 q11EdgeS001G030082F03LogH2_exact hBridge32
theorem q11EdgeS001G030082F03LogH0_exact : hsum (q11EdgeS001G030082F03LogY ^ 2) 0 6 = q11EdgeS001G030082F03LogH0 := by
  have hBridge1 : q11EdgeS001G030082F03LogY = N3.frac (96642725449) (2295665981001) := rfl
  have hInt2 : (2295665981001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2295665981001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5270082296325283692962001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (96642725449 : Int) * (96642725449 : Int) * (5270082296325283692962001 : Int) = (9339816382210792251601 : Int) * 2295665981001 * 2295665981001 := rfl
  have hBridge6 : (q11EdgeS001G030082F03LogY * q11EdgeS001G030082F03LogY) = N3.frac (9339816382210792251601) (5270082296325283692962001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G030082F03LogY ^ 2) = (q11EdgeS001G030082F03LogY * q11EdgeS001G030082F03LogY) := pow_two q11EdgeS001G030082F03LogY
  have hBridge8 : (q11EdgeS001G030082F03LogY ^ 2) = N3.frac (9339816382210792251601) (5270082296325283692962001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G030082F03LogH0 = N3.frac (1566045836836437548093703487061927364596069693518721591078260275595322143995423887653937501937288890656578626499451015496600012) (1565120266252571648331319584518711771046206869006160727156438447354580339831624715488341366752851803133137204964397668351850385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G030082F03LogH1 = N3.frac (99099441144132159669338791259095524091260237504198724080727454177211712644902953706017160525507716427) (296982130116620137937835323954194422520273096866967665413540694516153216980366236346540884262801480385) := rfl
  have hInt19 : (5270082296325283692962001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (296982130116620137937835323954194422520273096866967665413540694516153216980366236346540884262801480385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1565120266252571648331319584518711771046206869006160727156438447354580339831624715488341366752851803133137204964397668351850385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9339816382210792251601 : Int) * (99099441144132159669338791259095524091260237504198724080727454177211712644902953706017160525507716427 : Int) * (1565120266252571648331319584518711771046206869006160727156438447354580339831624715488341366752851803133137204964397668351850385 : Int) = (925570583865899762383902543215593549862824512560863921821828240741804163799172165596135184437087523441421535053347144749627 : Int) * 5270082296325283692962001 * 296982130116620137937835323954194422520273096866967665413540694516153216980366236346540884262801480385 := rfl
  have hBridge23 : ((q11EdgeS001G030082F03LogY ^ 2) * q11EdgeS001G030082F03LogH1) = N3.frac (925570583865899762383902543215593549862824512560863921821828240741804163799172165596135184437087523441421535053347144749627) (1565120266252571648331319584518711771046206869006160727156438447354580339831624715488341366752851803133137204964397668351850385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1565120266252571648331319584518711771046206869006160727156438447354580339831624715488341366752851803133137204964397668351850385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1565120266252571648331319584518711771046206869006160727156438447354580339831624715488341366752851803133137204964397668351850385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1565120266252571648331319584518711771046206869006160727156438447354580339831624715488341366752851803133137204964397668351850385 + (925570583865899762383902543215593549862824512560863921821828240741804163799172165596135184437087523441421535053347144749627 : Int) * 1) * (1565120266252571648331319584518711771046206869006160727156438447354580339831624715488341366752851803133137204964397668351850385 : Int) = (1566045836836437548093703487061927364596069693518721591078260275595322143995423887653937501937288890656578626499451015496600012 : Int) * 1 * 1565120266252571648331319584518711771046206869006160727156438447354580339831624715488341366752851803133137204964397668351850385 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G030082F03LogY ^ 2) * q11EdgeS001G030082F03LogH1)) = N3.frac (1566045836836437548093703487061927364596069693518721591078260275595322143995423887653937501937288890656578626499451015496600012) (1565120266252571648331319584518711771046206869006160727156438447354580339831624715488341366752851803133137204964397668351850385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1565120266252571648331319584518711771046206869006160727156438447354580339831624715488341366752851803133137204964397668351850385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1565120266252571648331319584518711771046206869006160727156438447354580339831624715488341366752851803133137204964397668351850385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1566045836836437548093703487061927364596069693518721591078260275595322143995423887653937501937288890656578626499451015496600012 : Int) * 1565120266252571648331319584518711771046206869006160727156438447354580339831624715488341366752851803133137204964397668351850385 = (1566045836836437548093703487061927364596069693518721591078260275595322143995423887653937501937288890656578626499451015496600012 : Int) * 1565120266252571648331319584518711771046206869006160727156438447354580339831624715488341366752851803133137204964397668351850385 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G030082F03LogY ^ 2) * q11EdgeS001G030082F03LogH1)) = q11EdgeS001G030082F03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G030082F03LogY ^ 2) 0 5 q11EdgeS001G030082F03LogH1 q11EdgeS001G030082F03LogH0 q11EdgeS001G030082F03LogH1_exact hBridge32
theorem q11EdgeS001G030082F03LogP0_exact : (q11EdgeS001G030082F03LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G030082F03LogP0 := by
  have hBridge1 : q11EdgeS001G030082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G030082F03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G030082F03LogP1_exact : (q11EdgeS001G030082F03LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G030082F03LogP1 := by
  have hBridge1 : q11EdgeS001G030082F03LogP1 = N3.frac (9339816382210792251601) (5270082296325283692962001) := rfl
  have hBridge2 : q11EdgeS001G030082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G030082F03LogY = N3.frac (96642725449) (2295665981001) := rfl
  have hInt4 : (2295665981001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2295665981001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5270082296325283692962001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (96642725449 : Int) * (96642725449 : Int) * (5270082296325283692962001 : Int) = (9339816382210792251601 : Int) * 2295665981001 * 2295665981001 := rfl
  have hBridge8 : (q11EdgeS001G030082F03LogY * q11EdgeS001G030082F03LogY) = N3.frac (9339816382210792251601) (5270082296325283692962001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G030082F03LogY ^ 2) = (q11EdgeS001G030082F03LogY * q11EdgeS001G030082F03LogY) := pow_two q11EdgeS001G030082F03LogY
  have hBridge10 : (q11EdgeS001G030082F03LogY ^ 2) = N3.frac (9339816382210792251601) (5270082296325283692962001) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5270082296325283692962001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5270082296325283692962001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (9339816382210792251601 : Int) * (5270082296325283692962001 : Int) = (9339816382210792251601 : Int) * 1 * 5270082296325283692962001 := rfl
  have hBridge15 : (q11EdgeS001G030082F03LogP0 * (q11EdgeS001G030082F03LogY ^ 2)) = N3.frac (9339816382210792251601) (5270082296325283692962001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5270082296325283692962001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5270082296325283692962001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (9339816382210792251601 : Int) * 5270082296325283692962001 = (9339816382210792251601 : Int) * 5270082296325283692962001 := rfl
  have hBridge19 : (q11EdgeS001G030082F03LogP0 * (q11EdgeS001G030082F03LogY ^ 2)) = q11EdgeS001G030082F03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G030082F03LogY ^ 2) 0 q11EdgeS001G030082F03LogP0 q11EdgeS001G030082F03LogP1 q11EdgeS001G030082F03LogP0_exact hBridge19
theorem q11EdgeS001G030082F03LogP2_exact : (q11EdgeS001G030082F03LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G030082F03LogP2 := by
  have hBridge1 : q11EdgeS001G030082F03LogP2 = N3.frac (87232170053413091773447804428499019287063201) (27773767410041175279018892022575589338900829924001) := rfl
  have hBridge2 : q11EdgeS001G030082F03LogP1 = N3.frac (9339816382210792251601) (5270082296325283692962001) := rfl
  have hBridge3 : q11EdgeS001G030082F03LogY = N3.frac (96642725449) (2295665981001) := rfl
  have hInt4 : (2295665981001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2295665981001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5270082296325283692962001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (96642725449 : Int) * (96642725449 : Int) * (5270082296325283692962001 : Int) = (9339816382210792251601 : Int) * 2295665981001 * 2295665981001 := rfl
  have hBridge8 : (q11EdgeS001G030082F03LogY * q11EdgeS001G030082F03LogY) = N3.frac (9339816382210792251601) (5270082296325283692962001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G030082F03LogY ^ 2) = (q11EdgeS001G030082F03LogY * q11EdgeS001G030082F03LogY) := pow_two q11EdgeS001G030082F03LogY
  have hBridge10 : (q11EdgeS001G030082F03LogY ^ 2) = N3.frac (9339816382210792251601) (5270082296325283692962001) := hBridge9.trans hBridge8
  have hInt11 : (5270082296325283692962001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5270082296325283692962001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (27773767410041175279018892022575589338900829924001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9339816382210792251601 : Int) * (9339816382210792251601 : Int) * (27773767410041175279018892022575589338900829924001 : Int) = (87232170053413091773447804428499019287063201 : Int) * 5270082296325283692962001 * 5270082296325283692962001 := rfl
  have hBridge15 : (q11EdgeS001G030082F03LogP1 * (q11EdgeS001G030082F03LogY ^ 2)) = N3.frac (87232170053413091773447804428499019287063201) (27773767410041175279018892022575589338900829924001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (27773767410041175279018892022575589338900829924001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (27773767410041175279018892022575589338900829924001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (87232170053413091773447804428499019287063201 : Int) * 27773767410041175279018892022575589338900829924001 = (87232170053413091773447804428499019287063201 : Int) * 27773767410041175279018892022575589338900829924001 := rfl
  have hBridge19 : (q11EdgeS001G030082F03LogP1 * (q11EdgeS001G030082F03LogY ^ 2)) = q11EdgeS001G030082F03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G030082F03LogY ^ 2) 1 q11EdgeS001G030082F03LogP1 q11EdgeS001G030082F03LogP2 q11EdgeS001G030082F03LogP1_exact hBridge19
theorem q11EdgeS001G030082F03LogP3_exact : (q11EdgeS001G030082F03LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G030082F03LogP3 := by
  have hBridge1 : q11EdgeS001G030082F03LogP3 = N3.frac (814732450920665275096517506473123200890580052657499159909580434801) (146370039929914124099596186486716661691151796076027936285451061979410886001) := rfl
  have hBridge2 : q11EdgeS001G030082F03LogP2 = N3.frac (87232170053413091773447804428499019287063201) (27773767410041175279018892022575589338900829924001) := rfl
  have hBridge3 : q11EdgeS001G030082F03LogY = N3.frac (96642725449) (2295665981001) := rfl
  have hInt4 : (2295665981001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2295665981001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5270082296325283692962001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (96642725449 : Int) * (96642725449 : Int) * (5270082296325283692962001 : Int) = (9339816382210792251601 : Int) * 2295665981001 * 2295665981001 := rfl
  have hBridge8 : (q11EdgeS001G030082F03LogY * q11EdgeS001G030082F03LogY) = N3.frac (9339816382210792251601) (5270082296325283692962001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G030082F03LogY ^ 2) = (q11EdgeS001G030082F03LogY * q11EdgeS001G030082F03LogY) := pow_two q11EdgeS001G030082F03LogY
  have hBridge10 : (q11EdgeS001G030082F03LogY ^ 2) = N3.frac (9339816382210792251601) (5270082296325283692962001) := hBridge9.trans hBridge8
  have hInt11 : (27773767410041175279018892022575589338900829924001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5270082296325283692962001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (146370039929914124099596186486716661691151796076027936285451061979410886001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (87232170053413091773447804428499019287063201 : Int) * (9339816382210792251601 : Int) * (146370039929914124099596186486716661691151796076027936285451061979410886001 : Int) = (814732450920665275096517506473123200890580052657499159909580434801 : Int) * 27773767410041175279018892022575589338900829924001 * 5270082296325283692962001 := rfl
  have hBridge15 : (q11EdgeS001G030082F03LogP2 * (q11EdgeS001G030082F03LogY ^ 2)) = N3.frac (814732450920665275096517506473123200890580052657499159909580434801) (146370039929914124099596186486716661691151796076027936285451061979410886001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (146370039929914124099596186486716661691151796076027936285451061979410886001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (146370039929914124099596186486716661691151796076027936285451061979410886001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (814732450920665275096517506473123200890580052657499159909580434801 : Int) * 146370039929914124099596186486716661691151796076027936285451061979410886001 = (814732450920665275096517506473123200890580052657499159909580434801 : Int) * 146370039929914124099596186486716661691151796076027936285451061979410886001 := rfl
  have hBridge19 : (q11EdgeS001G030082F03LogP2 * (q11EdgeS001G030082F03LogY ^ 2)) = q11EdgeS001G030082F03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G030082F03LogY ^ 2) 2 q11EdgeS001G030082F03LogP2 q11EdgeS001G030082F03LogP3 q11EdgeS001G030082F03LogP2_exact hBridge19
theorem q11EdgeS001G030082F03LogP4_exact : (q11EdgeS001G030082F03LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G030082F03LogP4 := by
  have hBridge1 : q11EdgeS001G030082F03LogP4 = N3.frac (7609451492227579806466959096865916112165500297199330906605348375296169121404919368366401) (771382156147065293345026815465440058494215836018097832242962842899099264884068146354651647435848001) := rfl
  have hBridge2 : q11EdgeS001G030082F03LogP3 = N3.frac (814732450920665275096517506473123200890580052657499159909580434801) (146370039929914124099596186486716661691151796076027936285451061979410886001) := rfl
  have hBridge3 : q11EdgeS001G030082F03LogY = N3.frac (96642725449) (2295665981001) := rfl
  have hInt4 : (2295665981001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2295665981001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5270082296325283692962001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (96642725449 : Int) * (96642725449 : Int) * (5270082296325283692962001 : Int) = (9339816382210792251601 : Int) * 2295665981001 * 2295665981001 := rfl
  have hBridge8 : (q11EdgeS001G030082F03LogY * q11EdgeS001G030082F03LogY) = N3.frac (9339816382210792251601) (5270082296325283692962001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G030082F03LogY ^ 2) = (q11EdgeS001G030082F03LogY * q11EdgeS001G030082F03LogY) := pow_two q11EdgeS001G030082F03LogY
  have hBridge10 : (q11EdgeS001G030082F03LogY ^ 2) = N3.frac (9339816382210792251601) (5270082296325283692962001) := hBridge9.trans hBridge8
  have hInt11 : (146370039929914124099596186486716661691151796076027936285451061979410886001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5270082296325283692962001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (771382156147065293345026815465440058494215836018097832242962842899099264884068146354651647435848001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (814732450920665275096517506473123200890580052657499159909580434801 : Int) * (9339816382210792251601 : Int) * (771382156147065293345026815465440058494215836018097832242962842899099264884068146354651647435848001 : Int) = (7609451492227579806466959096865916112165500297199330906605348375296169121404919368366401 : Int) * 146370039929914124099596186486716661691151796076027936285451061979410886001 * 5270082296325283692962001 := rfl
  have hBridge15 : (q11EdgeS001G030082F03LogP3 * (q11EdgeS001G030082F03LogY ^ 2)) = N3.frac (7609451492227579806466959096865916112165500297199330906605348375296169121404919368366401) (771382156147065293345026815465440058494215836018097832242962842899099264884068146354651647435848001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (771382156147065293345026815465440058494215836018097832242962842899099264884068146354651647435848001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (771382156147065293345026815465440058494215836018097832242962842899099264884068146354651647435848001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7609451492227579806466959096865916112165500297199330906605348375296169121404919368366401 : Int) * 771382156147065293345026815465440058494215836018097832242962842899099264884068146354651647435848001 = (7609451492227579806466959096865916112165500297199330906605348375296169121404919368366401 : Int) * 771382156147065293345026815465440058494215836018097832242962842899099264884068146354651647435848001 := rfl
  have hBridge19 : (q11EdgeS001G030082F03LogP3 * (q11EdgeS001G030082F03LogY ^ 2)) = q11EdgeS001G030082F03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G030082F03LogY ^ 2) 3 q11EdgeS001G030082F03LogP3 q11EdgeS001G030082F03LogP4 q11EdgeS001G030082F03LogP3_exact hBridge19
theorem q11EdgeS001G030082F03LogP5_exact : (q11EdgeS001G030082F03LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G030082F03LogP5 := by
  have hBridge1 : q11EdgeS001G030082F03LogP5 = N3.frac (71070879706745508962147735013148298290681025090685129396550826400522254489477899426388237516276990399946858001) (4065247444811874411250180739009640963756381477938079810795944019102806077484739520748938614942472215930226506401032904810001) := rfl
  have hBridge2 : q11EdgeS001G030082F03LogP4 = N3.frac (7609451492227579806466959096865916112165500297199330906605348375296169121404919368366401) (771382156147065293345026815465440058494215836018097832242962842899099264884068146354651647435848001) := rfl
  have hBridge3 : q11EdgeS001G030082F03LogY = N3.frac (96642725449) (2295665981001) := rfl
  have hInt4 : (2295665981001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2295665981001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5270082296325283692962001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (96642725449 : Int) * (96642725449 : Int) * (5270082296325283692962001 : Int) = (9339816382210792251601 : Int) * 2295665981001 * 2295665981001 := rfl
  have hBridge8 : (q11EdgeS001G030082F03LogY * q11EdgeS001G030082F03LogY) = N3.frac (9339816382210792251601) (5270082296325283692962001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G030082F03LogY ^ 2) = (q11EdgeS001G030082F03LogY * q11EdgeS001G030082F03LogY) := pow_two q11EdgeS001G030082F03LogY
  have hBridge10 : (q11EdgeS001G030082F03LogY ^ 2) = N3.frac (9339816382210792251601) (5270082296325283692962001) := hBridge9.trans hBridge8
  have hInt11 : (771382156147065293345026815465440058494215836018097832242962842899099264884068146354651647435848001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5270082296325283692962001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4065247444811874411250180739009640963756381477938079810795944019102806077484739520748938614942472215930226506401032904810001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7609451492227579806466959096865916112165500297199330906605348375296169121404919368366401 : Int) * (9339816382210792251601 : Int) * (4065247444811874411250180739009640963756381477938079810795944019102806077484739520748938614942472215930226506401032904810001 : Int) = (71070879706745508962147735013148298290681025090685129396550826400522254489477899426388237516276990399946858001 : Int) * 771382156147065293345026815465440058494215836018097832242962842899099264884068146354651647435848001 * 5270082296325283692962001 := rfl
  have hBridge15 : (q11EdgeS001G030082F03LogP4 * (q11EdgeS001G030082F03LogY ^ 2)) = N3.frac (71070879706745508962147735013148298290681025090685129396550826400522254489477899426388237516276990399946858001) (4065247444811874411250180739009640963756381477938079810795944019102806077484739520748938614942472215930226506401032904810001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4065247444811874411250180739009640963756381477938079810795944019102806077484739520748938614942472215930226506401032904810001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4065247444811874411250180739009640963756381477938079810795944019102806077484739520748938614942472215930226506401032904810001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (71070879706745508962147735013148298290681025090685129396550826400522254489477899426388237516276990399946858001 : Int) * 4065247444811874411250180739009640963756381477938079810795944019102806077484739520748938614942472215930226506401032904810001 = (71070879706745508962147735013148298290681025090685129396550826400522254489477899426388237516276990399946858001 : Int) * 4065247444811874411250180739009640963756381477938079810795944019102806077484739520748938614942472215930226506401032904810001 := rfl
  have hBridge19 : (q11EdgeS001G030082F03LogP4 * (q11EdgeS001G030082F03LogY ^ 2)) = q11EdgeS001G030082F03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G030082F03LogY ^ 2) 4 q11EdgeS001G030082F03LogP4 q11EdgeS001G030082F03LogP5 q11EdgeS001G030082F03LogP4_exact hBridge19
theorem q11EdgeS001G030082F03LogP6_exact : (q11EdgeS001G030082F03LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G030082F03LogP6 := by
  have hBridge1 : q11EdgeS001G030082F03LogP6 = N3.frac (663788966583194251266243937802023307514949069214948240016247476348462828936602091955675041029647029528318402980360232090776211909601) (21424188589084655086957745600543158538358313241296916567589452130085060958098118189235698749713006145095629309172492694348122959116677739263817772001) := rfl
  have hBridge2 : q11EdgeS001G030082F03LogP5 = N3.frac (71070879706745508962147735013148298290681025090685129396550826400522254489477899426388237516276990399946858001) (4065247444811874411250180739009640963756381477938079810795944019102806077484739520748938614942472215930226506401032904810001) := rfl
  have hBridge3 : q11EdgeS001G030082F03LogY = N3.frac (96642725449) (2295665981001) := rfl
  have hInt4 : (2295665981001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2295665981001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5270082296325283692962001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (96642725449 : Int) * (96642725449 : Int) * (5270082296325283692962001 : Int) = (9339816382210792251601 : Int) * 2295665981001 * 2295665981001 := rfl
  have hBridge8 : (q11EdgeS001G030082F03LogY * q11EdgeS001G030082F03LogY) = N3.frac (9339816382210792251601) (5270082296325283692962001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G030082F03LogY ^ 2) = (q11EdgeS001G030082F03LogY * q11EdgeS001G030082F03LogY) := pow_two q11EdgeS001G030082F03LogY
  have hBridge10 : (q11EdgeS001G030082F03LogY ^ 2) = N3.frac (9339816382210792251601) (5270082296325283692962001) := hBridge9.trans hBridge8
  have hInt11 : (4065247444811874411250180739009640963756381477938079810795944019102806077484739520748938614942472215930226506401032904810001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5270082296325283692962001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (21424188589084655086957745600543158538358313241296916567589452130085060958098118189235698749713006145095629309172492694348122959116677739263817772001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (71070879706745508962147735013148298290681025090685129396550826400522254489477899426388237516276990399946858001 : Int) * (9339816382210792251601 : Int) * (21424188589084655086957745600543158538358313241296916567589452130085060958098118189235698749713006145095629309172492694348122959116677739263817772001 : Int) = (663788966583194251266243937802023307514949069214948240016247476348462828936602091955675041029647029528318402980360232090776211909601 : Int) * 4065247444811874411250180739009640963756381477938079810795944019102806077484739520748938614942472215930226506401032904810001 * 5270082296325283692962001 := rfl
  have hBridge15 : (q11EdgeS001G030082F03LogP5 * (q11EdgeS001G030082F03LogY ^ 2)) = N3.frac (663788966583194251266243937802023307514949069214948240016247476348462828936602091955675041029647029528318402980360232090776211909601) (21424188589084655086957745600543158538358313241296916567589452130085060958098118189235698749713006145095629309172492694348122959116677739263817772001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (21424188589084655086957745600543158538358313241296916567589452130085060958098118189235698749713006145095629309172492694348122959116677739263817772001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (21424188589084655086957745600543158538358313241296916567589452130085060958098118189235698749713006145095629309172492694348122959116677739263817772001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (663788966583194251266243937802023307514949069214948240016247476348462828936602091955675041029647029528318402980360232090776211909601 : Int) * 21424188589084655086957745600543158538358313241296916567589452130085060958098118189235698749713006145095629309172492694348122959116677739263817772001 = (663788966583194251266243937802023307514949069214948240016247476348462828936602091955675041029647029528318402980360232090776211909601 : Int) * 21424188589084655086957745600543158538358313241296916567589452130085060958098118189235698749713006145095629309172492694348122959116677739263817772001 := rfl
  have hBridge19 : (q11EdgeS001G030082F03LogP5 * (q11EdgeS001G030082F03LogY ^ 2)) = q11EdgeS001G030082F03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G030082F03LogY ^ 2) 5 q11EdgeS001G030082F03LogP5 q11EdgeS001G030082F03LogP6 q11EdgeS001G030082F03LogP5_exact hBridge19
def q11EdgeS001G030082F03LogPositive : QI := ⟨((487905742399 : Rat) / 137438953472), ((1951622969597 : Rat) / 549755813888)⟩
theorem q11EdgeS001G030082F03LogPositive_exact : logPos q11EdgeS001G030082F03LogArgument q11EdgeS001G030082F03LogK = q11EdgeS001G030082F03LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G030082F03LogArgument q11EdgeS001G030082F03LogK q11EdgeS001G030082F03LogDown q11EdgeS001G030082F03LogUp q11EdgeS001G030082F03LogY q11EdgeS001G030082F03LogH0 q11EdgeS001G030082F03LogP6 q11EdgeS001G030082F03LogPositive
    q11EdgeS001G030082F03LogDown_exact q11EdgeS001G030082F03LogUp_exact q11EdgeS001G030082F03LogY_exact q11EdgeS001G030082F03LogH0_exact q11EdgeS001G030082F03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G030082F03LogDown = N3.frac (1196154353225) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G030082F03LogUp = N3.frac (598077176613) (549755813888) := rfl
  have hBridge6 : q11EdgeS001G030082F03LogY = N3.frac (96642725449) (2295665981001) := rfl
  have hBridge7 : q11EdgeS001G030082F03LogH0 = N3.frac (1566045836836437548093703487061927364596069693518721591078260275595322143995423887653937501937288890656578626499451015496600012) (1565120266252571648331319584518711771046206869006160727156438447354580339831624715488341366752851803133137204964397668351850385) := rfl
  have hBridge8 : q11EdgeS001G030082F03LogP6 = N3.frac (663788966583194251266243937802023307514949069214948240016247476348462828936602091955675041029647029528318402980360232090776211909601) (21424188589084655086957745600543158538358313241296916567589452130085060958098118189235698749713006145095629309172492694348122959116677739263817772001) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1196154353225 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1196154353224 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G030082F03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2295665981001 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2295665981000 rfl
  have hInt15 : (0 : Int) * 2295665981001 ≤ (96642725449 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 96642725449 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS001G030082F03LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2295665981001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1565120266252571648331319584518711771046206869006160727156438447354580339831624715488341366752851803133137204964397668351850385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3592993351411256207105558358666992190319556600037012667620264769439525969130234707645220702485054660554005147045325180596027664914604535385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (96642725449 : Int) * (1566045836836437548093703487061927364596069693518721591078260275595322143995423887653937501937288890656578626499451015496600012 : Int) * (3592993351411256207105558358666992190319556600037012667620264769439525969130234707645220702485054660554005147045325180596027664914604535385 : Int) = (151346937849933284679654519425739769957438086175199385468044755686921792990859794686915702723530315875121509546467960439862159352686105388 : Int) * 2295665981001 * 1565120266252571648331319584518711771046206869006160727156438447354580339831624715488341366752851803133137204964397668351850385 := rfl
  have hBridge21 : (q11EdgeS001G030082F03LogY * q11EdgeS001G030082F03LogH0) = N3.frac (151346937849933284679654519425739769957438086175199385468044755686921792990859794686915702723530315875121509546467960439862159352686105388) (3592993351411256207105558358666992190319556600037012667620264769439525969130234707645220702485054660554005147045325180596027664914604535385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (3592993351411256207105558358666992190319556600037012667620264769439525969130234707645220702485054660554005147045325180596027664914604535385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (3592993351411256207105558358666992190319556600037012667620264769439525969130234707645220702485054660554005147045325180596027664914604535385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (151346937849933284679654519425739769957438086175199385468044755686921792990859794686915702723530315875121509546467960439862159352686105388 : Int) * (3592993351411256207105558358666992190319556600037012667620264769439525969130234707645220702485054660554005147045325180596027664914604535385 : Int) = (302693875699866569359309038851479539914876172350398770936089511373843585981719589373831405447060631750243019092935920879724318705372210776 : Int) * 1 * 3592993351411256207105558358666992190319556600037012667620264769439525969130234707645220702485054660554005147045325180596027664914604535385 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS001G030082F03LogY * q11EdgeS001G030082F03LogH0)) = N3.frac (302693875699866569359309038851479539914876172350398770936089511373843585981719589373831405447060631750243019092935920879724318705372210776) (3592993351411256207105558358666992190319556600037012667620264769439525969130234707645220702485054660554005147045325180596027664914604535385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2295665981001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (21424188589084655086957745600543158538358313241296916567589452130085060958098118189235698749713006145095629309172492694348122959116677739263817772001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (49182780914511454800836578014706301924399406455125533997651689346031850529947201448103812128669617419289699202998918368695189341143559018727051121105173815753001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (96642725449 : Int) * (663788966583194251266243937802023307514949069214948240016247476348462828936602091955675041029647029528318402980360232090776211909601 : Int) * (49182780914511454800836578014706301924399406455125533997651689346031850529947201448103812128669617419289699202998918368695189341143559018727051121105173815753001 : Int) = (64150374853575077642558733482461571024866121359358340726635960155983614230101888599831354467689988144083671389885097249066804692879813450135849 : Int) * 2295665981001 * 21424188589084655086957745600543158538358313241296916567589452130085060958098118189235698749713006145095629309172492694348122959116677739263817772001 := rfl
  have hBridge31 : (q11EdgeS001G030082F03LogY * q11EdgeS001G030082F03LogP6) = N3.frac (64150374853575077642558733482461571024866121359358340726635960155983614230101888599831354467689988144083671389885097249066804692879813450135849) (49182780914511454800836578014706301924399406455125533997651689346031850529947201448103812128669617419289699202998918368695189341143559018727051121105173815753001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2295665981001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2295665981001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5270082296325283692962001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (96642725449 : Int) * (96642725449 : Int) * (5270082296325283692962001 : Int) = (9339816382210792251601 : Int) * 2295665981001 * 2295665981001 := rfl
  have hBridge36 : (q11EdgeS001G030082F03LogY * q11EdgeS001G030082F03LogY) = N3.frac (9339816382210792251601) (5270082296325283692962001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS001G030082F03LogY ^ 2) = (q11EdgeS001G030082F03LogY * q11EdgeS001G030082F03LogY) := pow_two q11EdgeS001G030082F03LogY
  have hBridge38 : (q11EdgeS001G030082F03LogY ^ 2) = N3.frac (9339816382210792251601) (5270082296325283692962001) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5270082296325283692962001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5270082296325283692962001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5270082296325283692962001 - (9339816382210792251601 : Int) * 1) * (5270082296325283692962001 : Int) = (5260742479943072900710400 : Int) * 1 * 5270082296325283692962001 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS001G030082F03LogY ^ 2)) = N3.frac (5260742479943072900710400) (5270082296325283692962001) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (49182780914511454800836578014706301924399406455125533997651689346031850529947201448103812128669617419289699202998918368695189341143559018727051121105173815753001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5270082296325283692962001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (49095617542655129323691499883567687188910267811580708920324917834476177354253687356603009825410641846122501410593630097211417614140666320811923439244206827110400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5260742479943072900710400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (64150374853575077642558733482461571024866121359358340726635960155983614230101888599831354467689988144083671389885097249066804692879813450135849 : Int) * 5270082296325283692962001 * (49095617542655129323691499883567687188910267811580708920324917834476177354253687356603009825410641846122501410593630097211417614140666320811923439244206827110400 : Int) = (64150374853575077642558733482461571024866121359358340726635960155983614230101888599831354467689988144083671389885097249066804692879813450135849 : Int) * 49182780914511454800836578014706301924399406455125533997651689346031850529947201448103812128669617419289699202998918368695189341143559018727051121105173815753001 * (5260742479943072900710400 : Int) := rfl
  have hBridge49 : ((q11EdgeS001G030082F03LogY * q11EdgeS001G030082F03LogP6) / ((1 : Rat) - (q11EdgeS001G030082F03LogY ^ 2))) = N3.frac (64150374853575077642558733482461571024866121359358340726635960155983614230101888599831354467689988144083671389885097249066804692879813450135849) (49095617542655129323691499883567687188910267811580708920324917834476177354253687356603009825410641846122501410593630097211417614140666320811923439244206827110400) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (49095617542655129323691499883567687188910267811580708920324917834476177354253687356603009825410641846122501410593630097211417614140666320811923439244206827110400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (24547808771327564661845749941783843594455133905790354460162458917238088677126843678301504912705320923061250705296815048605708807070333160405961719622103413555200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (64150374853575077642558733482461571024866121359358340726635960155983614230101888599831354467689988144083671389885097249066804692879813450135849 : Int) * (24547808771327564661845749941783843594455133905790354460162458917238088677126843678301504912705320923061250705296815048605708807070333160405961719622103413555200 : Int) = (64150374853575077642558733482461571024866121359358340726635960155983614230101888599831354467689988144083671389885097249066804692879813450135849 : Int) * 1 * 49095617542655129323691499883567687188910267811580708920324917834476177354253687356603009825410641846122501410593630097211417614140666320811923439244206827110400 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS001G030082F03LogY * q11EdgeS001G030082F03LogP6) / ((1 : Rat) - (q11EdgeS001G030082F03LogY ^ 2)))) = N3.frac (64150374853575077642558733482461571024866121359358340726635960155983614230101888599831354467689988144083671389885097249066804692879813450135849) (24547808771327564661845749941783843594455133905790354460162458917238088677126843678301504912705320923061250705296815048605708807070333160405961719622103413555200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge60 : (q11EdgeS001G030082F03LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS001G030082F03LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS001G030082F03LogK : Rat) = N3.frac (5) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS001G030082F03LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((598077176613 : Int) * 1099511627776 - (1196154353225 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS001G030082F03LogUp - q11EdgeS001G030082F03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1196154353225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1196154353225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1196154353225 : Int) = (1 : Int) * 1099511627776 * (1196154353225 : Int) := rfl
  have hBridge76 : ((q11EdgeS001G030082F03LogUp - q11EdgeS001G030082F03LogDown) / q11EdgeS001G030082F03LogDown) = N3.frac (1) (1196154353225) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (3592993351411256207105558358666992190319556600037012667620264769439525969130234707645220702485054660554005147045325180596027664914604535385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (24547808771327564661845749941783843594455133905790354460162458917238088677126843678301504912705320923061250705296815048605708807070333160405961719622103413555200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (630060425130740826320707581839118652257681770248619097810836445542444276046255654409738626092769903691905434769284919580879859381471884450419684136967320947916800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((302693875699866569359309038851479539914876172350398770936089511373843585981719589373831405447060631750243019092935920879724318705372210776 : Int) * 24547808771327564661845749941783843594455133905790354460162458917238088677126843678301504912705320923061250705296815048605708807070333160405961719622103413555200 - (64150374853575077642558733482461571024866121359358340726635960155983614230101888599831354467689988144083671389885097249066804692879813450135849 : Int) * 3592993351411256207105558358666992190319556600037012667620264769439525969130234707645220702485054660554005147045325180596027664914604535385) * (630060425130740826320707581839118652257681770248619097810836445542444276046255654409738626092769903691905434769284919580879859381471884450419684136967320947916800 : Int) = (53079817677096541934942488733258331033269032087051249595362721927522239326331449494537568402005719773471390862808360312287496406433161186298697086359121077688889 : Int) * 3592993351411256207105558358666992190319556600037012667620264769439525969130234707645220702485054660554005147045325180596027664914604535385 * 24547808771327564661845749941783843594455133905790354460162458917238088677126843678301504912705320923061250705296815048605708807070333160405961719622103413555200 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS001G030082F03LogY * q11EdgeS001G030082F03LogH0)) - ((2 : Rat) * ((q11EdgeS001G030082F03LogY * q11EdgeS001G030082F03LogP6) / ((1 : Rat) - (q11EdgeS001G030082F03LogY ^ 2))))) = N3.frac (53079817677096541934942488733258331033269032087051249595362721927522239326331449494537568402005719773471390862808360312287496406433161186298697086359121077688889) (630060425130740826320707581839118652257681770248619097810836445542444276046255654409738626092769903691905434769284919580879859381471884450419684136967320947916800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS001G030082F03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (630060425130740826320707581839118652257681770248619097810836445542444276046255654409738626092769903691905434769284919580879859381471884450419684136967320947916800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (2403489780924762063296156241756891831427313881868816748851152212304856399712584130896524910327033629195806254460467985461730420614135301400831924960965427200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((53079817677096541934942488733258331033269032087051249595362721927522239326331449494537568402005719773471390862808360312287496406433161186298697086359121077688889 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 630060425130740826320707581839118652257681770248619097810836445542444276046255654409738626092769903691905434769284919580879859381471884450419684136967320947916800) * (2403489780924762063296156241756891831427313881868816748851152212304856399712584130896524910327033629195806254460467985461730420614135301400831924960965427200000000000000000000 : Int) = (8532344261115890944734496467125679746470445679772417467456461444761990908598220384011718572739142161812260295465750579770322991044962845073999745727115202185112146965462080337 : Int) * 630060425130740826320707581839118652257681770248619097810836445542444276046255654409738626092769903691905434769284919580879859381471884450419684136967320947916800 * 200000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS001G030082F03LogY * q11EdgeS001G030082F03LogH0)) - ((2 : Rat) * ((q11EdgeS001G030082F03LogY * q11EdgeS001G030082F03LogP6) / ((1 : Rat) - (q11EdgeS001G030082F03LogY ^ 2))))) + ((q11EdgeS001G030082F03LogK : Rat) * L2.lo)) = N3.frac (8532344261115890944734496467125679746470445679772417467456461444761990908598220384011718572739142161812260295465750579770322991044962845073999745727115202185112146965462080337) (2403489780924762063296156241756891831427313881868816748851152212304856399712584130896524910327033629195806254460467985461730420614135301400831924960965427200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (3592993351411256207105558358666992190319556600037012667620264769439525969130234707645220702485054660554005147045325180596027664914604535385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (24547808771327564661845749941783843594455133905790354460162458917238088677126843678301504912705320923061250705296815048605708807070333160405961719622103413555200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1890181275392222478962122745517355956773045310745857293432509336627332828138766963229215878278309711075716304307854758742639578144415653351259052410901962843750400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((302693875699866569359309038851479539914876172350398770936089511373843585981719589373831405447060631750243019092935920879724318705372210776 : Int) * 24547808771327564661845749941783843594455133905790354460162458917238088677126843678301504912705320923061250705296815048605708807070333160405961719622103413555200 + (64150374853575077642558733482461571024866121359358340726635960155983614230101888599831354467689988144083671389885097249066804692879813450135849 : Int) * 3592993351411256207105558358666992190319556600037012667620264769439525969130234707645220702485054660554005147045325180596027664914604535385) * (1890181275392222478962122745517355956773045310745857293432509336627332828138766963229215878278309711075716304307854758742639578144415653351259052410901962843750400 : Int) = (159239453031289635683985193650336950053852052560235686615470855123751189880932212505089296641708003694442760612683255125747883261604459915184013962568634553987413 : Int) * 3592993351411256207105558358666992190319556600037012667620264769439525969130234707645220702485054660554005147045325180596027664914604535385 * 24547808771327564661845749941783843594455133905790354460162458917238088677126843678301504912705320923061250705296815048605708807070333160405961719622103413555200 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS001G030082F03LogY * q11EdgeS001G030082F03LogH0)) + ((2 : Rat) * ((q11EdgeS001G030082F03LogY * q11EdgeS001G030082F03LogP6) / ((1 : Rat) - (q11EdgeS001G030082F03LogY ^ 2))))) = N3.frac (159239453031289635683985193650336950053852052560235686615470855123751189880932212505089296641708003694442760612683255125747883261604459915184013962568634553987413) (1890181275392222478962122745517355956773045310745857293432509336627332828138766963229215878278309711075716304307854758742639578144415653351259052410901962843750400) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (1890181275392222478962122745517355956773045310745857293432509336627332828138766963229215878278309711075716304307854758742639578144415653351259052410901962843750400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1196154353225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1890181275392222478962122745517355956773045310745857293432509336627332828138766963229215878278309711075716304307854758742639578144415653351259052410901962843750400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((159239453031289635683985193650336950053852052560235686615470855123751189880932212505089296641708003694442760612683255125747883261604459915184013962568634553987413 : Int) * 1196154353225 + (1 : Int) * 1890181275392222478962122745517355956773045310745857293432509336627332828138766963229215878278309711075716304307854758742639578144415653351259052410901962843750400) * (1890181275392222478962122745517355956773045310745857293432509336627332828138766963229215878278309711075716304307854758742639578144415653351259052410901962843750400 : Int) = (159239453032869850871344608009970396553210175528515740722236159115760585626888435920094179957843974929041207275938482860621518352071811734275928009263223970328917 : Int) * 1890181275392222478962122745517355956773045310745857293432509336627332828138766963229215878278309711075716304307854758742639578144415653351259052410901962843750400 * 1196154353225 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS001G030082F03LogY * q11EdgeS001G030082F03LogH0)) + ((2 : Rat) * ((q11EdgeS001G030082F03LogY * q11EdgeS001G030082F03LogP6) / ((1 : Rat) - (q11EdgeS001G030082F03LogY ^ 2))))) + ((q11EdgeS001G030082F03LogUp - q11EdgeS001G030082F03LogDown) / q11EdgeS001G030082F03LogDown)) = N3.frac (159239453032869850871344608009970396553210175528515740722236159115760585626888435920094179957843974929041207275938482860621518352071811734275928009263223970328917) (1890181275392222478962122745517355956773045310745857293432509336627332828138766963229215878278309711075716304307854758742639578144415653351259052410901962843750400) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS001G030082F03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (1890181275392222478962122745517355956773045310745857293432509336627332828138766963229215878278309711075716304307854758742639578144415653351259052410901962843750400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (7210469342774286189888468725270675494281941645606450246553456636914569199137752392689574730981100887587418763381403956385191261842405904202495774882896281600000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((159239453032869850871344608009970396553210175528515740722236159115760585626888435920094179957843974929041207275938482860621518352071811734275928009263223970328917 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 1890181275392222478962122745517355956773045310745857293432509336627332828138766963229215878278309711075716304307854758742639578144415653351259052410901962843750400) * (7210469342774286189888468725270675494281941645606450246553456636914569199137752392689574730981100887587418763381403956385191261842405904202495774882896281600000000000000000000 : Int) = (25597032783353700914479856772696453438661419791525766698786671092277470353491868160853279111819876476376009379435066644398011250105986870370211802187250525241320271394335878669 : Int) * 1890181275392222478962122745517355956773045310745857293432509336627332828138766963229215878278309711075716304307854758742639578144415653351259052410901962843750400 * 100000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS001G030082F03LogY * q11EdgeS001G030082F03LogH0)) + ((2 : Rat) * ((q11EdgeS001G030082F03LogY * q11EdgeS001G030082F03LogP6) / ((1 : Rat) - (q11EdgeS001G030082F03LogY ^ 2))))) + ((q11EdgeS001G030082F03LogUp - q11EdgeS001G030082F03LogDown) / q11EdgeS001G030082F03LogDown)) + ((q11EdgeS001G030082F03LogK : Rat) * L2.hi)) = N3.frac (25597032783353700914479856772696453438661419791525766698786671092277470353491868160853279111819876476376009379435066644398011250105986870370211802187250525241320271394335878669) (7210469342774286189888468725270675494281941645606450246553456636914569199137752392689574730981100887587418763381403956385191261842405904202495774882896281600000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (2403489780924762063296156241756891831427313881868816748851152212304856399712584130896524910327033629195806254460467985461730420614135301400831924960965427200000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (3903245939192 : Int) * 2403489780924762063296156241756891831427313881868816748851152212304856399712584130896524910327033629195806254460467985461730420614135301400831924960965427200000000000000000000 ≤ (8532344261115890944734496467125679746470445679772417467456461444761990908598220384011718572739142161812260295465750579770322991044962845073999745727115202185112146965462080337 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 698008785987545609125145313936005325928595862413825610023535888505323938987054393159699506316848222145030871463410717586427045501363405029769824922505960705350803338152640512 rfl
  have hInt114 : (8532344261115890944734496467125679746470445679772417467456461444761990908598220384011718572739142161812260295465750579770322991044962845073999745727115202185112146965462080337 : Int) * 1099511627776 < ((3903245939192 : Int)+1) * 2403489780924762063296156241756891831427313881868816748851152212304856399712584130896524910327033629195806254460467985461730420614135301400831924960965427200000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1705480994937216454171010927820886505498718019454991138827616323799532460725529737736825404010185407050775382997057267875303375112771896371062100038459466494649196661847359487 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS001G030082F03LogY * q11EdgeS001G030082F03LogH0)) - ((2 : Rat) * ((q11EdgeS001G030082F03LogY * q11EdgeS001G030082F03LogP6) / ((1 : Rat) - (q11EdgeS001G030082F03LogY ^ 2))))) + ((q11EdgeS001G030082F03LogK : Rat) * L2.lo))) = N3.frac (3903245939192) 1099511627776 := root129_rdn_cert (3903245939192 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (7210469342774286189888468725270675494281941645606450246553456636914569199137752392689574730981100887587418763381403956385191261842405904202495774882896281600000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((3903245939194 : Int)-1) * 7210469342774286189888468725270675494281941645606450246553456636914569199137752392689574730981100887587418763381403956385191261842405904202495774882896281600000000000000000000 < (25597032783353700914479856772696453438661419791525766698786671092277470353491868160853279111819876476376009379435066644398011250105986870370211802187250525241320271394335878669 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1511501372221439021070290264763425866989458961973354808118484025999903332274249216244457947197015252455023265457625114195859260036475877385545896195622067332331141831426310143 rfl
  have hInt118 : (25597032783353700914479856772696453438661419791525766698786671092277470353491868160853279111819876476376009379435066644398011250105986870370211802187250525241320271394335878669 : Int) * 1099511627776 ≤ (3903245939194 : Int) * 7210469342774286189888468725270675494281941645606450246553456636914569199137752392689574730981100887587418763381403956385191261842405904202495774882896281600000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5698967970552847168818178460507249627292482683633095438434972610914665866863503176445116783784085635132395497923778842189332001805930026816949878687274214267668858168573689856 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS001G030082F03LogY * q11EdgeS001G030082F03LogH0)) + ((2 : Rat) * ((q11EdgeS001G030082F03LogY * q11EdgeS001G030082F03LogP6) / ((1 : Rat) - (q11EdgeS001G030082F03LogY ^ 2))))) + ((q11EdgeS001G030082F03LogUp - q11EdgeS001G030082F03LogDown) / q11EdgeS001G030082F03LogDown)) + ((q11EdgeS001G030082F03LogK : Rat) * L2.hi))) = N3.frac (3903245939194) 1099511627776 := root129_rup_cert (3903245939194 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS001G030082F03LogPositive.lo = N3.frac (487905742399) (137438953472) := rfl
  have hBridge121 : q11EdgeS001G030082F03LogPositive.hi = N3.frac (1951622969597) (549755813888) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (3903245939192 : Int) * 137438953472 = (487905742399 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS001G030082F03LogY * q11EdgeS001G030082F03LogH0)) - ((2 : Rat) * ((q11EdgeS001G030082F03LogY * q11EdgeS001G030082F03LogP6) / ((1 : Rat) - (q11EdgeS001G030082F03LogY ^ 2))))) + ((q11EdgeS001G030082F03LogK : Rat) * L2.lo))) = q11EdgeS001G030082F03LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (3903245939194 : Int) * 549755813888 = (1951622969597 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS001G030082F03LogY * q11EdgeS001G030082F03LogH0)) + ((2 : Rat) * ((q11EdgeS001G030082F03LogY * q11EdgeS001G030082F03LogP6) / ((1 : Rat) - (q11EdgeS001G030082F03LogY ^ 2))))) + ((q11EdgeS001G030082F03LogUp - q11EdgeS001G030082F03LogDown) / q11EdgeS001G030082F03LogDown)) + ((q11EdgeS001G030082F03LogK : Rat) * L2.hi))) = q11EdgeS001G030082F03LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS001G030082F03LogValue : QI := ⟨((487905742399 : Rat) / 137438953472), ((1951622969597 : Rat) / 549755813888)⟩
theorem q11EdgeS001G030082F03LogValue_exact : logI q11EdgeS001G030082F03LogArgument = q11EdgeS001G030082F03LogValue := by
  refine q11LogI082_exact q11EdgeS001G030082F03LogArgument q11EdgeS001G030082F03LogK q11EdgeS001G030082F03LogPositive q11EdgeS001G030082F03LogValue q11EdgeS001G030082F03LogK_exact q11EdgeS001G030082F03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G030082F03LogArgument = N3.frac (1400677808993129614217721238700918393697721) (40234709613440722488007594507218025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (40234709613440722488007594507218025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40234709613440722488007594507218024999999 rfl
  have hInt7 : (0 : Int) * 40234709613440722488007594507218025000000 < (1400677808993129614217721238700918393697721 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1400677808993129614217721238700918393697720 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G030082F03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G030082F03LogPositive.lo = N3.frac (487905742399) (137438953472) := rfl
  have hBridge10 : q11EdgeS001G030082F03LogPositive.hi = N3.frac (1951622969597) (549755813888) := rfl
  have hBridge11 : q11EdgeS001G030082F03LogValue.lo = N3.frac (487905742399) (137438953472) := rfl
  have hBridge12 : q11EdgeS001G030082F03LogValue.hi = N3.frac (1951622969597) (549755813888) := rfl
  have hInt13 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (487905742399 : Int) * 137438953472 = (487905742399 : Int) * 137438953472 := rfl
  have hBridge16 : q11EdgeS001G030082F03LogPositive.lo = q11EdgeS001G030082F03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1951622969597 : Int) * 549755813888 = (1951622969597 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS001G030082F03LogPositive.hi = q11EdgeS001G030082F03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G030082F03AtanMagnitude : Rat := ((1183242700714408727061 : Rat) / 24789517930000000000)
def q11EdgeS001G030082F03AtanReduced : Rat := ((24789517930000000000 : Rat) / 1183242700714408727061)
def q11EdgeS001G030082F03AtanRatio : Rat := ((24789517930000000000 : Rat) / 1183242700714408727061)
def q11EdgeS001G030082F03AtanDown : Rat := ((23035310671 : Rat) / 1099511627776)
def q11EdgeS001G030082F03AtanUp : Rat := ((1439706917 : Rat) / 68719476736)
def q11EdgeS001G030082F03AtanIndex : Nat := 0
theorem q11EdgeS001G030082F03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G030082F03AtanArgument = q11EdgeS001G030082F03AtanMagnitude := by
  have hBridge1 : q11EdgeS001G030082F03AtanArgument = N3.frac (1183242700714408727061) (24789517930000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (24789517930000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24789517929999999999 rfl
  have hInt5 : (0 : Int) * 24789517930000000000 ≤ (1183242700714408727061 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1183242700714408727061 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G030082F03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G030082F03AtanMagnitude = N3.frac (1183242700714408727061) (24789517930000000000) := rfl
  have hInt8 : (24789517930000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (24789517930000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1183242700714408727061 : Int) * 24789517930000000000 = (1183242700714408727061 : Int) * 24789517930000000000 := rfl
  have hBridge11 : q11EdgeS001G030082F03AtanArgument = q11EdgeS001G030082F03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G030082F03AtanReduced_exact : q11AtanPArg082 q11EdgeS001G030082F03AtanMagnitude = q11EdgeS001G030082F03AtanReduced := by
  have hBridge1 : q11EdgeS001G030082F03AtanMagnitude = N3.frac (1183242700714408727061) (24789517930000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (24789517930000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24789517929999999999 rfl
  have hInt5 : (1 : Int) * 24789517930000000000 < (1183242700714408727061 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1158453182784408727060 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G030082F03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (24789517930000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1183242700714408727061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1183242700714408727061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 24789517930000000000 * (1183242700714408727061 : Int) = (24789517930000000000 : Int) * 1 * (1183242700714408727061 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G030082F03AtanMagnitude) = N3.frac (24789517930000000000) (1183242700714408727061) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G030082F03AtanReduced = N3.frac (24789517930000000000) (1183242700714408727061) := rfl
  have hInt14 : (1183242700714408727061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1183242700714408727061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (24789517930000000000 : Int) * 1183242700714408727061 = (24789517930000000000 : Int) * 1183242700714408727061 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G030082F03AtanMagnitude) = q11EdgeS001G030082F03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G030082F03AtanIndex_exact : atIdx q11EdgeS001G030082F03AtanReduced = q11EdgeS001G030082F03AtanIndex := by
  have hBridge1 : q11EdgeS001G030082F03AtanReduced = N3.frac (24789517930000000000) (1183242700714408727061) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (1183242700714408727061 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1183242700714408727060 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (24789517930000000000 : Int) * 8 < (1 : Int) * 1183242700714408727061 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 984926557274408727060 rfl
  have hBridge13 : q11EdgeS001G030082F03AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G030082F03AtanIndex]
theorem q11EdgeS001G030082F03AtanRatio_exact : (q11EdgeS001G030082F03AtanReduced - (q11EdgeS001G030082F03AtanIndex : Rat) / 4) / (1 + q11EdgeS001G030082F03AtanReduced * ((q11EdgeS001G030082F03AtanIndex : Rat) / 4)) = q11EdgeS001G030082F03AtanRatio := by
  have hBridge1 : q11EdgeS001G030082F03AtanReduced = N3.frac (24789517930000000000) (1183242700714408727061) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G030082F03AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G030082F03AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G030082F03AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G030082F03AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (1183242700714408727061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1183242700714408727061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((24789517930000000000 : Int) * 1 - (0 : Int) * 1183242700714408727061) * (1183242700714408727061 : Int) = (24789517930000000000 : Int) * 1183242700714408727061 * 1 := rfl
  have hBridge16 : (q11EdgeS001G030082F03AtanReduced - ((q11EdgeS001G030082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (24789517930000000000) (1183242700714408727061) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (1183242700714408727061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (24789517930000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1183242700714408727061 * 1 := rfl
  have hBridge22 : (q11EdgeS001G030082F03AtanReduced * ((q11EdgeS001G030082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G030082F03AtanReduced * ((q11EdgeS001G030082F03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1183242700714408727061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1183242700714408727061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (24789517930000000000 : Int) * 1 * (1183242700714408727061 : Int) = (24789517930000000000 : Int) * 1183242700714408727061 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G030082F03AtanReduced - ((q11EdgeS001G030082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G030082F03AtanReduced * ((q11EdgeS001G030082F03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (24789517930000000000) (1183242700714408727061) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G030082F03AtanRatio = N3.frac (24789517930000000000) (1183242700714408727061) := rfl
  have hInt35 : (1183242700714408727061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (1183242700714408727061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (24789517930000000000 : Int) * 1183242700714408727061 = (24789517930000000000 : Int) * 1183242700714408727061 := rfl
  have hBridge38 : ((q11EdgeS001G030082F03AtanReduced - ((q11EdgeS001G030082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G030082F03AtanReduced * ((q11EdgeS001G030082F03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G030082F03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G030082F03AtanDown_exact : rdn q11EdgeS001G030082F03AtanRatio = q11EdgeS001G030082F03AtanDown := by
  have hBridge1 : q11EdgeS001G030082F03AtanRatio = N3.frac (24789517930000000000) (1183242700714408727061) := rfl
  have hInt2 : 0 < (1183242700714408727061 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (23035310671 : Int) * 1183242700714408727061 ≤ (24789517930000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 847159349756220232069 rfl
  have hInt4 : (24789517930000000000 : Int) * 1099511627776 < ((23035310671 : Int)+1) * 1183242700714408727061 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 336083350958188494991 rfl
  have hBridge5 : (rdn q11EdgeS001G030082F03AtanRatio) = N3.frac (23035310671) 1099511627776 := root129_rdn_cert (23035310671 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G030082F03AtanDown = N3.frac (23035310671) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (23035310671 : Int) * 1099511627776 = (23035310671 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G030082F03AtanRatio) = q11EdgeS001G030082F03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G030082F03AtanUp_exact : rup q11EdgeS001G030082F03AtanRatio = q11EdgeS001G030082F03AtanUp := by
  have hBridge1 : q11EdgeS001G030082F03AtanRatio = N3.frac (24789517930000000000) (1183242700714408727061) := rfl
  have hInt2 : 0 < (1183242700714408727061 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((23035310672 : Int)-1) * 1183242700714408727061 < (24789517930000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 847159349756220232068 rfl
  have hInt4 : (24789517930000000000 : Int) * 1099511627776 ≤ (23035310672 : Int) * 1183242700714408727061 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 336083350958188494992 rfl
  have hBridge5 : (rup q11EdgeS001G030082F03AtanRatio) = N3.frac (23035310672) 1099511627776 := root129_rup_cert (23035310672 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G030082F03AtanUp = N3.frac (1439706917) (68719476736) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (23035310672 : Int) * 68719476736 = (1439706917 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G030082F03AtanRatio) = q11EdgeS001G030082F03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G030082F03AtanH0 : Rat := ((8946187084510190002729670719932486087846275372818572620234590580924652298908597230219513868716016555188710552302382698925093 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS001G030082F03AtanH1 : Rat := ((2466415518931897895850034276357115555001505137858975961690849676525843505890391828989477770035892667 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS001G030082F03AtanH2 : Rat := ((1224041269398627900113387854337489023217666424366233527744447564635321992293 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS001G030082F03AtanH3 : Rat := ((144639285341949989022148828610615057103942369485695 : Rat) / (693 * 2 ^ 160))
def q11EdgeS001G030082F03AtanH4 : Rat := ((13293408385921535543535767 : Rat) / (99 * 2 ^ 80))
def q11EdgeS001G030082F03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G030082F03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G030082F03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G030082F03AtanP1 : Rat := ((530625537709486470241 : Rat) / (1 * 2 ^ 80))
def q11EdgeS001G030082F03AtanP2 : Rat := ((281563461269481648035101340289033378598081 : Rat) / (1 * 2 ^ 160))
def q11EdgeS001G030082F03AtanP3 : Rat := ((149404763035462867485193690900439634919925532297880081706207521 : Rat) / (1 * 2 ^ 240))
def q11EdgeS001G030082F03AtanP4 : Rat := ((79277982722050892066114324342752194902625155110006112905556223000901627852936882561 : Rat) / (1 * 2 ^ 320))
def q11EdgeS001G030082F03AtanP5 : Rat := ((42066922210411632473205825266117779060442012652774081737526762218841179017320342841887720510566238367201 : Rat) / (1 * 2 ^ 400))
def q11EdgeS001G030082F03AtanP6 : Rat := ((22321783217682811625109153766423288396731715980206346611935575263011794889697684507878180834880013993949212615307464716965441 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS001G030082F03AtanH6_exact : hsum (-q11EdgeS001G030082F03AtanDown ^ 2) 6 0 = q11EdgeS001G030082F03AtanH6 := by
  have hBridge1 : q11EdgeS001G030082F03AtanDown = N3.frac (23035310671) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (23035310671 : Int) * (23035310671 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (530625537709486470241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G030082F03AtanDown * q11EdgeS001G030082F03AtanDown) = N3.frac (530625537709486470241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G030082F03AtanDown ^ 2) = (q11EdgeS001G030082F03AtanDown * q11EdgeS001G030082F03AtanDown) := pow_two q11EdgeS001G030082F03AtanDown
  have hBridge8 : (q11EdgeS001G030082F03AtanDown ^ 2) = N3.frac (530625537709486470241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G030082F03AtanDown ^ 2)) = N3.frac (-530625537709486470241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (530625537709486470241) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G030082F03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G030082F03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G030082F03AtanH5_exact : hsum (-q11EdgeS001G030082F03AtanDown ^ 2) 5 1 = q11EdgeS001G030082F03AtanH5 := by
  have hBridge1 : q11EdgeS001G030082F03AtanDown = N3.frac (23035310671) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (23035310671 : Int) * (23035310671 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (530625537709486470241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G030082F03AtanDown * q11EdgeS001G030082F03AtanDown) = N3.frac (530625537709486470241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G030082F03AtanDown ^ 2) = (q11EdgeS001G030082F03AtanDown * q11EdgeS001G030082F03AtanDown) := pow_two q11EdgeS001G030082F03AtanDown
  have hBridge8 : (q11EdgeS001G030082F03AtanDown ^ 2) = N3.frac (530625537709486470241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G030082F03AtanDown ^ 2)) = N3.frac (-530625537709486470241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (530625537709486470241) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G030082F03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G030082F03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-530625537709486470241 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G030082F03AtanDown ^ 2)) * q11EdgeS001G030082F03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G030082F03AtanDown ^ 2)) * q11EdgeS001G030082F03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G030082F03AtanDown ^ 2)) * q11EdgeS001G030082F03AtanH6)) = q11EdgeS001G030082F03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G030082F03AtanDown ^ 2) 5 0 q11EdgeS001G030082F03AtanH6 q11EdgeS001G030082F03AtanH5 q11EdgeS001G030082F03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_8b5e7bcd248de4eb : q11EdgeS001G030082F03AtanH4 = N3.frac (13293408385921535543535767) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G030082F03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G030082F03AtanH4_exact : hsum (-q11EdgeS001G030082F03AtanDown ^ 2) 4 2 = q11EdgeS001G030082F03AtanH4 := by
  have hBridge1 : q11EdgeS001G030082F03AtanDown = N3.frac (23035310671) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (23035310671 : Int) * (23035310671 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (530625537709486470241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G030082F03AtanDown * q11EdgeS001G030082F03AtanDown) = N3.frac (530625537709486470241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G030082F03AtanDown ^ 2) = (q11EdgeS001G030082F03AtanDown * q11EdgeS001G030082F03AtanDown) := pow_two q11EdgeS001G030082F03AtanDown
  have hBridge8 : (q11EdgeS001G030082F03AtanDown ^ 2) = N3.frac (530625537709486470241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G030082F03AtanDown ^ 2)) = N3.frac (-530625537709486470241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (530625537709486470241) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G030082F03AtanH4 = N3.frac (13293408385921535543535767) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_8b5e7bcd248de4eb
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G030082F03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-530625537709486470241 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-530625537709486470241 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G030082F03AtanDown ^ 2)) * q11EdgeS001G030082F03AtanH5) = N3.frac (-530625537709486470241) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-530625537709486470241 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13293408385921535543535767 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G030082F03AtanDown ^ 2)) * q11EdgeS001G030082F03AtanH5)) = N3.frac (13293408385921535543535767) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13293408385921535543535767 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13293408385921535543535767 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G030082F03AtanDown ^ 2)) * q11EdgeS001G030082F03AtanH5)) = q11EdgeS001G030082F03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G030082F03AtanDown ^ 2) 4 1 q11EdgeS001G030082F03AtanH5 q11EdgeS001G030082F03AtanH4 q11EdgeS001G030082F03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_9ee6dabde33d66ba : q11EdgeS001G030082F03AtanH3 = N3.frac (144639285341949989022148828610615057103942369485695) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G030082F03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G030082F03AtanH3_exact : hsum (-q11EdgeS001G030082F03AtanDown ^ 2) 3 3 = q11EdgeS001G030082F03AtanH3 := by
  have hBridge1 : q11EdgeS001G030082F03AtanDown = N3.frac (23035310671) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (23035310671 : Int) * (23035310671 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (530625537709486470241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G030082F03AtanDown * q11EdgeS001G030082F03AtanDown) = N3.frac (530625537709486470241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G030082F03AtanDown ^ 2) = (q11EdgeS001G030082F03AtanDown * q11EdgeS001G030082F03AtanDown) := pow_two q11EdgeS001G030082F03AtanDown
  have hBridge8 : (q11EdgeS001G030082F03AtanDown ^ 2) = N3.frac (530625537709486470241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G030082F03AtanDown ^ 2)) = N3.frac (-530625537709486470241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (530625537709486470241) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G030082F03AtanH3 = N3.frac (144639285341949989022148828610615057103942369485695) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_9ee6dabde33d66ba
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G030082F03AtanH4 = N3.frac (13293408385921535543535767) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_8b5e7bcd248de4eb
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-530625537709486470241 : Int) * (13293408385921535543535767 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-7053821972771411430852832613851691713564609847 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G030082F03AtanDown ^ 2)) * q11EdgeS001G030082F03AtanH4) = N3.frac (-7053821972771411430852832613851691713564609847) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-7053821972771411430852832613851691713564609847 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144639285341949989022148828610615057103942369485695 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G030082F03AtanDown ^ 2)) * q11EdgeS001G030082F03AtanH4)) = N3.frac (144639285341949989022148828610615057103942369485695) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144639285341949989022148828610615057103942369485695 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144639285341949989022148828610615057103942369485695 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G030082F03AtanDown ^ 2)) * q11EdgeS001G030082F03AtanH4)) = q11EdgeS001G030082F03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G030082F03AtanDown ^ 2) 3 2 q11EdgeS001G030082F03AtanH4 q11EdgeS001G030082F03AtanH3 q11EdgeS001G030082F03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_d113e30facc83899 : q11EdgeS001G030082F03AtanH2 = N3.frac (1224041269398627900113387854337489023217666424366233527744447564635321992293) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G030082F03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G030082F03AtanH2_exact : hsum (-q11EdgeS001G030082F03AtanDown ^ 2) 2 4 = q11EdgeS001G030082F03AtanH2 := by
  have hBridge1 : q11EdgeS001G030082F03AtanDown = N3.frac (23035310671) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (23035310671 : Int) * (23035310671 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (530625537709486470241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G030082F03AtanDown * q11EdgeS001G030082F03AtanDown) = N3.frac (530625537709486470241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G030082F03AtanDown ^ 2) = (q11EdgeS001G030082F03AtanDown * q11EdgeS001G030082F03AtanDown) := pow_two q11EdgeS001G030082F03AtanDown
  have hBridge8 : (q11EdgeS001G030082F03AtanDown ^ 2) = N3.frac (530625537709486470241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G030082F03AtanDown ^ 2)) = N3.frac (-530625537709486470241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (530625537709486470241) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G030082F03AtanH2 = N3.frac (1224041269398627900113387854337489023217666424366233527744447564635321992293) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_d113e30facc83899
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G030082F03AtanH3 = N3.frac (144639285341949989022148828610615057103942369485695) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_9ee6dabde33d66ba
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-530625537709486470241 : Int) * (144639285341949989022148828610615057103942369485695 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-76749298558488057567462735470701650155983233714082046765106572092702495 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G030082F03AtanDown ^ 2)) * q11EdgeS001G030082F03AtanH3) = N3.frac (-76749298558488057567462735470701650155983233714082046765106572092702495) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-76749298558488057567462735470701650155983233714082046765106572092702495 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1224041269398627900113387854337489023217666424366233527744447564635321992293 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G030082F03AtanDown ^ 2)) * q11EdgeS001G030082F03AtanH3)) = N3.frac (1224041269398627900113387854337489023217666424366233527744447564635321992293) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1224041269398627900113387854337489023217666424366233527744447564635321992293 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1224041269398627900113387854337489023217666424366233527744447564635321992293 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G030082F03AtanDown ^ 2)) * q11EdgeS001G030082F03AtanH3)) = q11EdgeS001G030082F03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G030082F03AtanDown ^ 2) 2 3 q11EdgeS001G030082F03AtanH3 q11EdgeS001G030082F03AtanH2 q11EdgeS001G030082F03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_16f5b229f072e7e0 : q11EdgeS001G030082F03AtanH1 = N3.frac (2466415518931897895850034276357115555001505137858975961690849676525843505890391828989477770035892667) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G030082F03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G030082F03AtanH1_exact : hsum (-q11EdgeS001G030082F03AtanDown ^ 2) 1 5 = q11EdgeS001G030082F03AtanH1 := by
  have hBridge1 : q11EdgeS001G030082F03AtanDown = N3.frac (23035310671) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (23035310671 : Int) * (23035310671 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (530625537709486470241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G030082F03AtanDown * q11EdgeS001G030082F03AtanDown) = N3.frac (530625537709486470241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G030082F03AtanDown ^ 2) = (q11EdgeS001G030082F03AtanDown * q11EdgeS001G030082F03AtanDown) := pow_two q11EdgeS001G030082F03AtanDown
  have hBridge8 : (q11EdgeS001G030082F03AtanDown ^ 2) = N3.frac (530625537709486470241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G030082F03AtanDown ^ 2)) = N3.frac (-530625537709486470241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (530625537709486470241) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G030082F03AtanH1 = N3.frac (2466415518931897895850034276357115555001505137858975961690849676525843505890391828989477770035892667) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_16f5b229f072e7e0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G030082F03AtanH2 = N3.frac (1224041269398627900113387854337489023217666424366233527744447564635321992293) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_d113e30facc83899
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-530625537709486470241 : Int) * (1224041269398627900113387854337489023217666424366233527744447564635321992293 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-649507556753249316215794268717137364618585462957987597983380508820277386248006287043440375852613 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G030082F03AtanDown ^ 2)) * q11EdgeS001G030082F03AtanH2) = N3.frac (-649507556753249316215794268717137364618585462957987597983380508820277386248006287043440375852613) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-649507556753249316215794268717137364618585462957987597983380508820277386248006287043440375852613 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2466415518931897895850034276357115555001505137858975961690849676525843505890391828989477770035892667 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G030082F03AtanDown ^ 2)) * q11EdgeS001G030082F03AtanH2)) = N3.frac (2466415518931897895850034276357115555001505137858975961690849676525843505890391828989477770035892667) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2466415518931897895850034276357115555001505137858975961690849676525843505890391828989477770035892667 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2466415518931897895850034276357115555001505137858975961690849676525843505890391828989477770035892667 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G030082F03AtanDown ^ 2)) * q11EdgeS001G030082F03AtanH2)) = q11EdgeS001G030082F03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G030082F03AtanDown ^ 2) 1 4 q11EdgeS001G030082F03AtanH2 q11EdgeS001G030082F03AtanH1 q11EdgeS001G030082F03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_8031d032e27d32f9 : q11EdgeS001G030082F03AtanH0 = N3.frac (8946187084510190002729670719932486087846275372818572620234590580924652298908597230219513868716016555188710552302382698925093) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G030082F03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G030082F03AtanH0_exact : hsum (-q11EdgeS001G030082F03AtanDown ^ 2) 0 6 = q11EdgeS001G030082F03AtanH0 := by
  have hBridge1 : q11EdgeS001G030082F03AtanDown = N3.frac (23035310671) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (23035310671 : Int) * (23035310671 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (530625537709486470241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G030082F03AtanDown * q11EdgeS001G030082F03AtanDown) = N3.frac (530625537709486470241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G030082F03AtanDown ^ 2) = (q11EdgeS001G030082F03AtanDown * q11EdgeS001G030082F03AtanDown) := pow_two q11EdgeS001G030082F03AtanDown
  have hBridge8 : (q11EdgeS001G030082F03AtanDown ^ 2) = N3.frac (530625537709486470241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G030082F03AtanDown ^ 2)) = N3.frac (-530625537709486470241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (530625537709486470241) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G030082F03AtanH0 = N3.frac (8946187084510190002729670719932486087846275372818572620234590580924652298908597230219513868716016555188710552302382698925093) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_8031d032e27d32f9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G030082F03AtanH1 = N3.frac (2466415518931897895850034276357115555001505137858975961690849676525843505890391828989477770035892667) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_16f5b229f072e7e0
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-530625537709486470241 : Int) * (2466415518931897895850034276357115555001505137858975961690849676525843505890391828989477770035892667 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-1308743060948260428089211057950056706155199334686851723644089488691711379757509172207280399661030736693938583187365622747 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G030082F03AtanDown ^ 2)) * q11EdgeS001G030082F03AtanH1) = N3.frac (-1308743060948260428089211057950056706155199334686851723644089488691711379757509172207280399661030736693938583187365622747) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-1308743060948260428089211057950056706155199334686851723644089488691711379757509172207280399661030736693938583187365622747 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8946187084510190002729670719932486087846275372818572620234590580924652298908597230219513868716016555188710552302382698925093 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G030082F03AtanDown ^ 2)) * q11EdgeS001G030082F03AtanH1)) = N3.frac (8946187084510190002729670719932486087846275372818572620234590580924652298908597230219513868716016555188710552302382698925093) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8946187084510190002729670719932486087846275372818572620234590580924652298908597230219513868716016555188710552302382698925093 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8946187084510190002729670719932486087846275372818572620234590580924652298908597230219513868716016555188710552302382698925093 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G030082F03AtanDown ^ 2)) * q11EdgeS001G030082F03AtanH1)) = q11EdgeS001G030082F03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G030082F03AtanDown ^ 2) 0 5 q11EdgeS001G030082F03AtanH1 q11EdgeS001G030082F03AtanH0 q11EdgeS001G030082F03AtanH1_exact hBridge33
theorem q11EdgeS001G030082F03AtanP0_exact : (q11EdgeS001G030082F03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G030082F03AtanP0 := by
  have hBridge1 : q11EdgeS001G030082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G030082F03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_f6010eca733ef8a2 : q11EdgeS001G030082F03AtanP1 = N3.frac (530625537709486470241) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G030082F03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G030082F03AtanP1_exact : (q11EdgeS001G030082F03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G030082F03AtanP1 := by
  have hBridge1 : q11EdgeS001G030082F03AtanP1 = N3.frac (530625537709486470241) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_f6010eca733ef8a2
  have hBridge2 : q11EdgeS001G030082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G030082F03AtanDown = N3.frac (23035310671) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (23035310671 : Int) * (23035310671 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (530625537709486470241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G030082F03AtanDown * q11EdgeS001G030082F03AtanDown) = N3.frac (530625537709486470241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G030082F03AtanDown ^ 2) = (q11EdgeS001G030082F03AtanDown * q11EdgeS001G030082F03AtanDown) := pow_two q11EdgeS001G030082F03AtanDown
  have hBridge10 : (q11EdgeS001G030082F03AtanDown ^ 2) = N3.frac (530625537709486470241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (530625537709486470241 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (530625537709486470241 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G030082F03AtanP0 * (q11EdgeS001G030082F03AtanDown ^ 2)) = N3.frac (530625537709486470241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (530625537709486470241 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (530625537709486470241 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G030082F03AtanP0 * (q11EdgeS001G030082F03AtanDown ^ 2)) = q11EdgeS001G030082F03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G030082F03AtanDown ^ 2) 0 q11EdgeS001G030082F03AtanP0 q11EdgeS001G030082F03AtanP1 q11EdgeS001G030082F03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_e17b2d4f250ecedc : q11EdgeS001G030082F03AtanP2 = N3.frac (281563461269481648035101340289033378598081) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G030082F03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G030082F03AtanP2_exact : (q11EdgeS001G030082F03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G030082F03AtanP2 := by
  have hBridge1 : q11EdgeS001G030082F03AtanP2 = N3.frac (281563461269481648035101340289033378598081) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_e17b2d4f250ecedc
  have hBridge2 : q11EdgeS001G030082F03AtanP1 = N3.frac (530625537709486470241) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_f6010eca733ef8a2
  have hBridge3 : q11EdgeS001G030082F03AtanDown = N3.frac (23035310671) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (23035310671 : Int) * (23035310671 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (530625537709486470241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G030082F03AtanDown * q11EdgeS001G030082F03AtanDown) = N3.frac (530625537709486470241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G030082F03AtanDown ^ 2) = (q11EdgeS001G030082F03AtanDown * q11EdgeS001G030082F03AtanDown) := pow_two q11EdgeS001G030082F03AtanDown
  have hBridge10 : (q11EdgeS001G030082F03AtanDown ^ 2) = N3.frac (530625537709486470241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (530625537709486470241 : Int) * (530625537709486470241 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (281563461269481648035101340289033378598081 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G030082F03AtanP1 * (q11EdgeS001G030082F03AtanDown ^ 2)) = N3.frac (281563461269481648035101340289033378598081) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (281563461269481648035101340289033378598081 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (281563461269481648035101340289033378598081 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G030082F03AtanP1 * (q11EdgeS001G030082F03AtanDown ^ 2)) = q11EdgeS001G030082F03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G030082F03AtanDown ^ 2) 1 q11EdgeS001G030082F03AtanP1 q11EdgeS001G030082F03AtanP2 q11EdgeS001G030082F03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_c1e219da2a029909 : q11EdgeS001G030082F03AtanP3 = N3.frac (149404763035462867485193690900439634919925532297880081706207521) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G030082F03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G030082F03AtanP3_exact : (q11EdgeS001G030082F03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G030082F03AtanP3 := by
  have hBridge1 : q11EdgeS001G030082F03AtanP3 = N3.frac (149404763035462867485193690900439634919925532297880081706207521) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_c1e219da2a029909
  have hBridge2 : q11EdgeS001G030082F03AtanP2 = N3.frac (281563461269481648035101340289033378598081) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_e17b2d4f250ecedc
  have hBridge3 : q11EdgeS001G030082F03AtanDown = N3.frac (23035310671) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (23035310671 : Int) * (23035310671 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (530625537709486470241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G030082F03AtanDown * q11EdgeS001G030082F03AtanDown) = N3.frac (530625537709486470241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G030082F03AtanDown ^ 2) = (q11EdgeS001G030082F03AtanDown * q11EdgeS001G030082F03AtanDown) := pow_two q11EdgeS001G030082F03AtanDown
  have hBridge10 : (q11EdgeS001G030082F03AtanDown ^ 2) = N3.frac (530625537709486470241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (281563461269481648035101340289033378598081 : Int) * (530625537709486470241 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (149404763035462867485193690900439634919925532297880081706207521 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G030082F03AtanP2 * (q11EdgeS001G030082F03AtanDown ^ 2)) = N3.frac (149404763035462867485193690900439634919925532297880081706207521) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (149404763035462867485193690900439634919925532297880081706207521 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (149404763035462867485193690900439634919925532297880081706207521 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G030082F03AtanP2 * (q11EdgeS001G030082F03AtanDown ^ 2)) = q11EdgeS001G030082F03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G030082F03AtanDown ^ 2) 2 q11EdgeS001G030082F03AtanP2 q11EdgeS001G030082F03AtanP3 q11EdgeS001G030082F03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_55ebd9810029e5cc : q11EdgeS001G030082F03AtanP4 = N3.frac (79277982722050892066114324342752194902625155110006112905556223000901627852936882561) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G030082F03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G030082F03AtanP4_exact : (q11EdgeS001G030082F03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G030082F03AtanP4 := by
  have hBridge1 : q11EdgeS001G030082F03AtanP4 = N3.frac (79277982722050892066114324342752194902625155110006112905556223000901627852936882561) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_55ebd9810029e5cc
  have hBridge2 : q11EdgeS001G030082F03AtanP3 = N3.frac (149404763035462867485193690900439634919925532297880081706207521) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_c1e219da2a029909
  have hBridge3 : q11EdgeS001G030082F03AtanDown = N3.frac (23035310671) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (23035310671 : Int) * (23035310671 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (530625537709486470241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G030082F03AtanDown * q11EdgeS001G030082F03AtanDown) = N3.frac (530625537709486470241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G030082F03AtanDown ^ 2) = (q11EdgeS001G030082F03AtanDown * q11EdgeS001G030082F03AtanDown) := pow_two q11EdgeS001G030082F03AtanDown
  have hBridge10 : (q11EdgeS001G030082F03AtanDown ^ 2) = N3.frac (530625537709486470241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (149404763035462867485193690900439634919925532297880081706207521 : Int) * (530625537709486470241 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (79277982722050892066114324342752194902625155110006112905556223000901627852936882561 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G030082F03AtanP3 * (q11EdgeS001G030082F03AtanDown ^ 2)) = N3.frac (79277982722050892066114324342752194902625155110006112905556223000901627852936882561) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (79277982722050892066114324342752194902625155110006112905556223000901627852936882561 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (79277982722050892066114324342752194902625155110006112905556223000901627852936882561 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G030082F03AtanP3 * (q11EdgeS001G030082F03AtanDown ^ 2)) = q11EdgeS001G030082F03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G030082F03AtanDown ^ 2) 3 q11EdgeS001G030082F03AtanP3 q11EdgeS001G030082F03AtanP4 q11EdgeS001G030082F03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_d1d8949b876d5a8b : q11EdgeS001G030082F03AtanP5 = N3.frac (42066922210411632473205825266117779060442012652774081737526762218841179017320342841887720510566238367201) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G030082F03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G030082F03AtanP5_exact : (q11EdgeS001G030082F03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G030082F03AtanP5 := by
  have hBridge1 : q11EdgeS001G030082F03AtanP5 = N3.frac (42066922210411632473205825266117779060442012652774081737526762218841179017320342841887720510566238367201) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_d1d8949b876d5a8b
  have hBridge2 : q11EdgeS001G030082F03AtanP4 = N3.frac (79277982722050892066114324342752194902625155110006112905556223000901627852936882561) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_55ebd9810029e5cc
  have hBridge3 : q11EdgeS001G030082F03AtanDown = N3.frac (23035310671) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (23035310671 : Int) * (23035310671 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (530625537709486470241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G030082F03AtanDown * q11EdgeS001G030082F03AtanDown) = N3.frac (530625537709486470241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G030082F03AtanDown ^ 2) = (q11EdgeS001G030082F03AtanDown * q11EdgeS001G030082F03AtanDown) := pow_two q11EdgeS001G030082F03AtanDown
  have hBridge10 : (q11EdgeS001G030082F03AtanDown ^ 2) = N3.frac (530625537709486470241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (79277982722050892066114324342752194902625155110006112905556223000901627852936882561 : Int) * (530625537709486470241 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (42066922210411632473205825266117779060442012652774081737526762218841179017320342841887720510566238367201 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G030082F03AtanP4 * (q11EdgeS001G030082F03AtanDown ^ 2)) = N3.frac (42066922210411632473205825266117779060442012652774081737526762218841179017320342841887720510566238367201) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (42066922210411632473205825266117779060442012652774081737526762218841179017320342841887720510566238367201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (42066922210411632473205825266117779060442012652774081737526762218841179017320342841887720510566238367201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G030082F03AtanP4 * (q11EdgeS001G030082F03AtanDown ^ 2)) = q11EdgeS001G030082F03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G030082F03AtanDown ^ 2) 4 q11EdgeS001G030082F03AtanP4 q11EdgeS001G030082F03AtanP5 q11EdgeS001G030082F03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_d580f0bdf85cb5bd : q11EdgeS001G030082F03AtanP6 = N3.frac (22321783217682811625109153766423288396731715980206346611935575263011794889697684507878180834880013993949212615307464716965441) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS001G030082F03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G030082F03AtanP6_exact : (q11EdgeS001G030082F03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G030082F03AtanP6 := by
  have hBridge1 : q11EdgeS001G030082F03AtanP6 = N3.frac (22321783217682811625109153766423288396731715980206346611935575263011794889697684507878180834880013993949212615307464716965441) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_d580f0bdf85cb5bd
  have hBridge2 : q11EdgeS001G030082F03AtanP5 = N3.frac (42066922210411632473205825266117779060442012652774081737526762218841179017320342841887720510566238367201) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_d1d8949b876d5a8b
  have hBridge3 : q11EdgeS001G030082F03AtanDown = N3.frac (23035310671) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (23035310671 : Int) * (23035310671 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (530625537709486470241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G030082F03AtanDown * q11EdgeS001G030082F03AtanDown) = N3.frac (530625537709486470241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G030082F03AtanDown ^ 2) = (q11EdgeS001G030082F03AtanDown * q11EdgeS001G030082F03AtanDown) := pow_two q11EdgeS001G030082F03AtanDown
  have hBridge10 : (q11EdgeS001G030082F03AtanDown ^ 2) = N3.frac (530625537709486470241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (42066922210411632473205825266117779060442012652774081737526762218841179017320342841887720510566238367201 : Int) * (530625537709486470241 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (22321783217682811625109153766423288396731715980206346611935575263011794889697684507878180834880013993949212615307464716965441 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G030082F03AtanP5 * (q11EdgeS001G030082F03AtanDown ^ 2)) = N3.frac (22321783217682811625109153766423288396731715980206346611935575263011794889697684507878180834880013993949212615307464716965441) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (22321783217682811625109153766423288396731715980206346611935575263011794889697684507878180834880013993949212615307464716965441 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (22321783217682811625109153766423288396731715980206346611935575263011794889697684507878180834880013993949212615307464716965441 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G030082F03AtanP5 * (q11EdgeS001G030082F03AtanDown ^ 2)) = q11EdgeS001G030082F03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G030082F03AtanDown ^ 2) 5 q11EdgeS001G030082F03AtanP5 q11EdgeS001G030082F03AtanP6 q11EdgeS001G030082F03AtanP5_exact hBridge19
def q11EdgeS001G030082F03AtanSeries : QI := ⟨((3238732320254661453444124212804536852265633848918373090288881342325842069495180834201169489827499171550732399749915619582033096206182585283952186024272834995449 : Rat) / (45045 * 2 ^ 520)), ((3238732320395280616896671414100390659956258662167996302227012409746288704914086184848352446252639468198792036853707714072637829588158857577814570059286935886599 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS001G030082F03AtanShifted : QI := ⟨((3238732320254661453444124212804536852265633848918373090288881342325842069495180834201169489827499171550732399749915619582033096206182585283952186024272834995449 : Rat) / (45045 * 2 ^ 520)), ((3238732320395280616896671414100390659956258662167996302227012409746288704914086184848352446252639468198792036853707714072637829588158857577814570059286935886599 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS001G030082F03AtanPositive : QI := ⟨((4570500679058583444052442247490415379786989417282997930935103988647162882723802395172288197629946352510950934565001303656966538786141997512019689140380754486377514494524905557 : Rat) / (859165191650390625 * 2 ^ 520)), ((4570500679061265541758771769199806250724699685627613421001973444941372069579773528727599685555771640116574396948992166418711715373219127074770844686733754964025171750859843499 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS001G030082F03AtanValue : QI := ⟨((1704076884863 : Rat) / 1099511627776), ((1704076884865 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_1fab11b0b933028d : q11EdgeS001G030082F03AtanSeries.lo = N3.frac (3238732320254661453444124212804536852265633848918373090288881342325842069495180834201169489827499171550732399749915619582033096206182585283952186024272834995449) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G030082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c306c062ebb72d42 : q11EdgeS001G030082F03AtanSeries.hi = N3.frac (3238732320395280616896671414100390659956258662167996302227012409746288704914086184848352446252639468198792036853707714072637829588158857577814570059286935886599) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G030082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G030082F03AtanSeries_exact : atser q11EdgeS001G030082F03AtanRatio = q11EdgeS001G030082F03AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G030082F03AtanRatio q11EdgeS001G030082F03AtanDown q11EdgeS001G030082F03AtanUp q11EdgeS001G030082F03AtanH0 q11EdgeS001G030082F03AtanP6 q11EdgeS001G030082F03AtanSeries
    q11EdgeS001G030082F03AtanDown_exact q11EdgeS001G030082F03AtanUp_exact q11EdgeS001G030082F03AtanH0_exact q11EdgeS001G030082F03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G030082F03AtanDown = N3.frac (23035310671) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G030082F03AtanUp = N3.frac (1439706917) (68719476736) := rfl
  have hBridge6 : q11EdgeS001G030082F03AtanH0 = N3.frac (8946187084510190002729670719932486087846275372818572620234590580924652298908597230219513868716016555188710552302382698925093) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_8031d032e27d32f9
  have hBridge7 : q11EdgeS001G030082F03AtanP6 = N3.frac (22321783217682811625109153766423288396731715980206346611935575263011794889697684507878180834880013993949212615307464716965441) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_d580f0bdf85cb5bd
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (23035310671 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 23035310671 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G030082F03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (23035310671 : Int) * (8946187084510190002729670719932486087846275372818572620234590580924652298908597230219513868716016555188710552302382698925093 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (206078198812579958578116303063177049178924350503092169225878294932089732148013891430916611492466549222351164604181379803274975012567403 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G030082F03AtanDown * q11EdgeS001G030082F03AtanH0) = N3.frac (206078198812579958578116303063177049178924350503092169225878294932089732148013891430916611492466549222351164604181379803274975012567403) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (23035310671 : Int) * (22321783217682811625109153766423288396731715980206346611935575263011794889697684507878180834880013993949212615307464716965441 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (514189211150037586521159741295470216708144578642988480891844252820579230421516339908317642553779275359447626789439859940670017805520911 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G030082F03AtanDown * q11EdgeS001G030082F03AtanP6) = N3.frac (514189211150037586521159741295470216708144578642988480891844252820579230421516339908317642553779275359447626789439859940670017805520911) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (514189211150037586521159741295470216708144578642988480891844252820579230421516339908317642553779275359447626789439859940670017805520911 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (514189211150037586521159741295470216708144578642988480891844252820579230421516339908317642553779275359447626789439859940670017805520911 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G030082F03AtanDown * q11EdgeS001G030082F03AtanP6) / (13 : Rat)) = N3.frac (514189211150037586521159741295470216708144578642988480891844252820579230421516339908317642553779275359447626789439859940670017805520911) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((206078198812579958578116303063177049178924350503092169225878294932089732148013891430916611492466549222351164604181379803274975012567403 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (514189211150037586521159741295470216708144578642988480891844252820579230421516339908317642553779275359447626789439859940670017805520911 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (3238732320254661453444124212804536852265633848918373090288881342325842069495180834201169489827499171550732399749915619582033096206182585283952186024272834995449 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G030082F03AtanDown * q11EdgeS001G030082F03AtanH0) - ((q11EdgeS001G030082F03AtanDown * q11EdgeS001G030082F03AtanP6) / (13 : Rat))) = N3.frac (3238732320254661453444124212804536852265633848918373090288881342325842069495180834201169489827499171550732399749915619582033096206182585283952186024272834995449) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((206078198812579958578116303063177049178924350503092169225878294932089732148013891430916611492466549222351164604181379803274975012567403 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (514189211150037586521159741295470216708144578642988480891844252820579230421516339908317642553779275359447626789439859940670017805520911 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (3238732320254661453447687544037806612740225485925550698890668784255837979667761314873216103894320279786297041012813309960274068259833403513341029247665094908679 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G030082F03AtanDown * q11EdgeS001G030082F03AtanH0) + ((q11EdgeS001G030082F03AtanDown * q11EdgeS001G030082F03AtanP6) / (13 : Rat))) = N3.frac (3238732320254661453447687544037806612740225485925550698890668784255837979667761314873216103894320279786297041012813309960274068259833403513341029247665094908679) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1439706917 : Int) * 1099511627776 - (23035310671 : Int) * 68719476736) * (1099511627776 : Int) = (1 : Int) * 68719476736 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS001G030082F03AtanUp - q11EdgeS001G030082F03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((3238732320254661453447687544037806612740225485925550698890668784255837979667761314873216103894320279786297041012813309960274068259833403513341029247665094908679 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (3238732320395280616896671414100390659956258662167996302227012409746288704914086184848352446252639468198792036853707714072637829588158857577814570059286935886599 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G030082F03AtanDown * q11EdgeS001G030082F03AtanH0) + ((q11EdgeS001G030082F03AtanDown * q11EdgeS001G030082F03AtanP6) / (13 : Rat))) + (q11EdgeS001G030082F03AtanUp - q11EdgeS001G030082F03AtanDown)) = N3.frac (3238732320395280616896671414100390659956258662167996302227012409746288704914086184848352446252639468198792036853707714072637829588158857577814570059286935886599) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G030082F03AtanSeries.lo = N3.frac (3238732320254661453444124212804536852265633848918373090288881342325842069495180834201169489827499171550732399749915619582033096206182585283952186024272834995449) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1fab11b0b933028d
  have hBridge52 : q11EdgeS001G030082F03AtanSeries.hi = N3.frac (3238732320395280616896671414100390659956258662167996302227012409746288704914086184848352446252639468198792036853707714072637829588158857577814570059286935886599) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c306c062ebb72d42
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (3238732320254661453444124212804536852265633848918373090288881342325842069495180834201169489827499171550732399749915619582033096206182585283952186024272834995449 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (3238732320254661453444124212804536852265633848918373090288881342325842069495180834201169489827499171550732399749915619582033096206182585283952186024272834995449 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G030082F03AtanDown * q11EdgeS001G030082F03AtanH0) - ((q11EdgeS001G030082F03AtanDown * q11EdgeS001G030082F03AtanP6) / (13 : Rat))) = q11EdgeS001G030082F03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (3238732320395280616896671414100390659956258662167996302227012409746288704914086184848352446252639468198792036853707714072637829588158857577814570059286935886599 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (3238732320395280616896671414100390659956258662167996302227012409746288704914086184848352446252639468198792036853707714072637829588158857577814570059286935886599 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G030082F03AtanDown * q11EdgeS001G030082F03AtanH0) + ((q11EdgeS001G030082F03AtanDown * q11EdgeS001G030082F03AtanP6) / (13 : Rat))) + (q11EdgeS001G030082F03AtanUp - q11EdgeS001G030082F03AtanDown)) = q11EdgeS001G030082F03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_cbfe78c1ca2798a4 : q11EdgeS001G030082F03AtanShifted.lo = N3.frac (3238732320254661453444124212804536852265633848918373090288881342325842069495180834201169489827499171550732399749915619582033096206182585283952186024272834995449) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G030082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_0868c7ef1143e9bd : q11EdgeS001G030082F03AtanShifted.hi = N3.frac (3238732320395280616896671414100390659956258662167996302227012409746288704914086184848352446252639468198792036853707714072637829588158857577814570059286935886599) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G030082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G030082F03AtanShifted_exact : atanS q11EdgeS001G030082F03AtanReduced = q11EdgeS001G030082F03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G030082F03AtanReduced q11EdgeS001G030082F03AtanRatio q11EdgeS001G030082F03AtanIndex q11EdgeS001G030082F03AtanSeries q11EdgeS001G030082F03AtanShifted
    q11EdgeS001G030082F03AtanIndex_exact q11EdgeS001G030082F03AtanRatio_exact q11EdgeS001G030082F03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G030082F03AtanSeries.lo = N3.frac (3238732320254661453444124212804536852265633848918373090288881342325842069495180834201169489827499171550732399749915619582033096206182585283952186024272834995449) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1fab11b0b933028d
  have hBridge5 : q11EdgeS001G030082F03AtanSeries.hi = N3.frac (3238732320395280616896671414100390659956258662167996302227012409746288704914086184848352446252639468198792036853707714072637829588158857577814570059286935886599) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c306c062ebb72d42
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (3238732320254661453444124212804536852265633848918373090288881342325842069495180834201169489827499171550732399749915619582033096206182585283952186024272834995449 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (3238732320254661453444124212804536852265633848918373090288881342325842069495180834201169489827499171550732399749915619582033096206182585283952186024272834995449 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G030082F03AtanSeries.lo) = N3.frac (3238732320254661453444124212804536852265633848918373090288881342325842069495180834201169489827499171550732399749915619582033096206182585283952186024272834995449) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (3238732320395280616896671414100390659956258662167996302227012409746288704914086184848352446252639468198792036853707714072637829588158857577814570059286935886599 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (3238732320395280616896671414100390659956258662167996302227012409746288704914086184848352446252639468198792036853707714072637829588158857577814570059286935886599 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G030082F03AtanSeries.hi) = N3.frac (3238732320395280616896671414100390659956258662167996302227012409746288704914086184848352446252639468198792036853707714072637829588158857577814570059286935886599) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G030082F03AtanShifted.lo = N3.frac (3238732320254661453444124212804536852265633848918373090288881342325842069495180834201169489827499171550732399749915619582033096206182585283952186024272834995449) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cbfe78c1ca2798a4
  have hBridge17 : q11EdgeS001G030082F03AtanShifted.hi = N3.frac (3238732320395280616896671414100390659956258662167996302227012409746288704914086184848352446252639468198792036853707714072637829588158857577814570059286935886599) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0868c7ef1143e9bd
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (3238732320254661453444124212804536852265633848918373090288881342325842069495180834201169489827499171550732399749915619582033096206182585283952186024272834995449 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (3238732320254661453444124212804536852265633848918373090288881342325842069495180834201169489827499171550732399749915619582033096206182585283952186024272834995449 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G030082F03AtanSeries.lo) = q11EdgeS001G030082F03AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (3238732320395280616896671414100390659956258662167996302227012409746288704914086184848352446252639468198792036853707714072637829588158857577814570059286935886599 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (3238732320395280616896671414100390659956258662167996302227012409746288704914086184848352446252639468198792036853707714072637829588158857577814570059286935886599 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G030082F03AtanSeries.hi) = q11EdgeS001G030082F03AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G030082F03AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_322c710b1655f68d : q11EdgeS001G030082F03AtanPositive.lo = N3.frac (4570500679058583444052442247490415379786989417282997930935103988647162882723802395172288197629946352510950934565001303656966538786141997512019689140380754486377514494524905557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G030082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1e8806b29169b0cf : q11EdgeS001G030082F03AtanPositive.hi = N3.frac (4570500679061265541758771769199806250724699685627613421001973444941372069579773528727599685555771640116574396948992166418711715373219127074770844686733754964025171750859843499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G030082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G030082F03AtanPositive_exact : atanP q11EdgeS001G030082F03AtanMagnitude = q11EdgeS001G030082F03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G030082F03AtanMagnitude q11EdgeS001G030082F03AtanReduced q11EdgeS001G030082F03AtanShifted q11EdgeS001G030082F03AtanPositive
    q11EdgeS001G030082F03AtanReduced_exact q11EdgeS001G030082F03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G030082F03AtanMagnitude = N3.frac (1183242700714408727061) (24789517930000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (24789517930000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24789517929999999999 rfl
  have hInt7 : (1 : Int) * 24789517930000000000 < (1183242700714408727061 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1158453182784408727060 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G030082F03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G030082F03AtanShifted.lo = N3.frac (3238732320254661453444124212804536852265633848918373090288881342325842069495180834201169489827499171550732399749915619582033096206182585283952186024272834995449) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cbfe78c1ca2798a4
  have hBridge24 : q11EdgeS001G030082F03AtanShifted.hi = N3.frac (3238732320395280616896671414100390659956258662167996302227012409746288704914086184848352446252639468198792036853707714072637829588158857577814570059286935886599) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0868c7ef1143e9bd
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (3238732320395280616896671414100390659956258662167996302227012409746288704914086184848352446252639468198792036853707714072637829588158857577814570059286935886599 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4570500679058583444052442247490415379786989417282997930935103988647162882723802395172288197629946352510950934565001303656966538786141997512019689140380754486377514494524905557 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G030082F03AtanShifted.hi) = N3.frac (4570500679058583444052442247490415379786989417282997930935103988647162882723802395172288197629946352510950934565001303656966538786141997512019689140380754486377514494524905557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (3238732320254661453444124212804536852265633848918373090288881342325842069495180834201169489827499171550732399749915619582033096206182585283952186024272834995449 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4570500679061265541758771769199806250724699685627613421001973444941372069579773528727599685555771640116574396948992166418711715373219127074770844686733754964025171750859843499 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G030082F03AtanShifted.lo) = N3.frac (4570500679061265541758771769199806250724699685627613421001973444941372069579773528727599685555771640116574396948992166418711715373219127074770844686733754964025171750859843499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G030082F03AtanPositive.lo = N3.frac (4570500679058583444052442247490415379786989417282997930935103988647162882723802395172288197629946352510950934565001303656966538786141997512019689140380754486377514494524905557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_322c710b1655f68d
  have hBridge46 : q11EdgeS001G030082F03AtanPositive.hi = N3.frac (4570500679061265541758771769199806250724699685627613421001973444941372069579773528727599685555771640116574396948992166418711715373219127074770844686733754964025171750859843499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1e8806b29169b0cf
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4570500679058583444052442247490415379786989417282997930935103988647162882723802395172288197629946352510950934565001303656966538786141997512019689140380754486377514494524905557 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4570500679058583444052442247490415379786989417282997930935103988647162882723802395172288197629946352510950934565001303656966538786141997512019689140380754486377514494524905557 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G030082F03AtanShifted.hi) = q11EdgeS001G030082F03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4570500679061265541758771769199806250724699685627613421001973444941372069579773528727599685555771640116574396948992166418711715373219127074770844686733754964025171750859843499 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4570500679061265541758771769199806250724699685627613421001973444941372069579773528727599685555771640116574396948992166418711715373219127074770844686733754964025171750859843499 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G030082F03AtanShifted.lo) = q11EdgeS001G030082F03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G030082F03AtanValue_exact : atanI q11EdgeS001G030082F03AtanArgument = q11EdgeS001G030082F03AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G030082F03AtanArgument q11EdgeS001G030082F03AtanMagnitude q11EdgeS001G030082F03AtanPositive q11EdgeS001G030082F03AtanValue
    q11EdgeS001G030082F03AtanMagnitude_exact q11EdgeS001G030082F03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G030082F03AtanArgument = N3.frac (1183242700714408727061) (24789517930000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (24789517930000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24789517929999999999 rfl
  have hInt7 : (0 : Int) * 24789517930000000000 ≤ (1183242700714408727061 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1183242700714408727061 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G030082F03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G030082F03AtanPositive.lo = N3.frac (4570500679058583444052442247490415379786989417282997930935103988647162882723802395172288197629946352510950934565001303656966538786141997512019689140380754486377514494524905557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_322c710b1655f68d
  have hBridge10 : q11EdgeS001G030082F03AtanPositive.hi = N3.frac (4570500679061265541758771769199806250724699685627613421001973444941372069579773528727599685555771640116574396948992166418711715373219127074770844686733754964025171750859843499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1e8806b29169b0cf
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1704076884863 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4570500679058583444052442247490415379786989417282997930935103988647162882723802395172288197629946352510950934565001303656966538786141997512019689140380754486377514494524905557 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 863929160003665489219127701457021503428875268717807003038763277055845284591455348679613840593613269941256376715062380704472494026457561455538168721402640320112748749737951232 rfl
  have hInt13 : (4570500679058583444052442247490415379786989417282997930935103988647162882723802395172288197629946352510950934565001303656966538786141997512019689140380754486377514494524905557 : Int) * 1099511627776 < ((1704076884863 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2085068438649968721475754896414962572803097550562390065806733916461961652589515957814724185582793785235977437015456487267731332395730589146205501783866198079887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS001G030082F03AtanPositive.lo) = N3.frac (1704076884863) 1099511627776 := root129_rdn_cert (1704076884863 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1704076884865 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4570500679061265541758771769199806250724699685627613421001973444941372069579773528727599685555771640116574396948992166418711715373219127074770844686733754964025171750859843499 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 863929176290679711460131633741186077054844857685204912735297886200203068078912262222007737859616871922921641261605484506007599206443582449352673696214935225878453218101428223 rfl
  have hInt17 : (4570500679061265541758771769199806250724699685627613421001973444941372069579773528727599685555771640116574396948992166418711715373219127074770844686733754964025171750859843499 : Int) * 1099511627776 ≤ (1704076884865 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2085068422362954499234750964130797999177127961594992156110199307317603869102059044272330288316790183254312172468913383466196227215744568152390996809053903174121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS001G030082F03AtanPositive.hi) = N3.frac (1704076884865) 1099511627776 := root129_rup_cert (1704076884865 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G030082F03AtanValue.lo = N3.frac (1704076884863) (1099511627776) := rfl
  have hBridge20 : q11EdgeS001G030082F03AtanValue.hi = N3.frac (1704076884865) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1704076884863 : Int) * 1099511627776 = (1704076884863 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G030082F03AtanPositive.lo) = q11EdgeS001G030082F03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1704076884865 : Int) * 1099511627776 = (1704076884865 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G030082F03AtanPositive.hi) = q11EdgeS001G030082F03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G030082F03 : EV := ⟨⟨((2618573108079 : Rat) / 549755813888), ((5237146216165 : Rat) / 1099511627776)⟩, ⟨((487905742399 : Rat) / 274877906944), ((1951622969597 : Rat) / 1099511627776)⟩, ⟨((1704076884863 : Rat) / 1099511627776), ((1704076884865 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS001G030082F03AtU_exact : edge q11EdgeS001G030082F03U q11EdgeS001G030082Y = q11EdgeS001G030082F03 := by
  refine q11Edge082_exact q11EdgeS001G030082F03U q11EdgeS001G030082Y q11EdgeS001G030082F03LogArgument q11EdgeS001G030082F03AtanArgument q11EdgeS001G030082F03LogValue q11EdgeS001G030082F03AtanValue q11EdgeS001G030082F03
    q11EdgeS001G030082F03LogArgument_exact q11EdgeS001G030082F03AtanArgument_exact q11EdgeS001G030082F03LogValue_exact q11EdgeS001G030082F03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G030082F03U = N3.frac (1183242700714408727061) (200585915790318445000) := rfl
  have hBridge5 : q11EdgeS001G030082Y = N3.frac (4957903586000000) (40117183158063689) := rfl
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
  have hInt17 : 0 < (200585915790318445000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 200585915790318444999 rfl
  have hInt18 : (0 : Int) * 200585915790318445000 ≤ (1183242700714408727061 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1183242700714408727061 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G030082F03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (40117183158063689 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40117183158063688 rfl
  have hInt22 : (0 : Int) * 40117183158063689 ≤ (4957903586000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4957903586000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G030082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G030082F03LogValue.lo = N3.frac (487905742399) (137438953472) := rfl
  have hBridge25 : q11EdgeS001G030082F03LogValue.hi = N3.frac (1951622969597) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (487905742399 : Int) * (274877906944 : Int) = (487905742399 : Int) * 2 * 137438953472 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G030082F03LogValue.lo) = N3.frac (487905742399) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1951622969597 : Int) * (1099511627776 : Int) = (1951622969597 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G030082F03LogValue.hi) = N3.frac (1951622969597) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G030082F03AtanValue.lo = N3.frac (1704076884863) (1099511627776) := rfl
  have hBridge37 : q11EdgeS001G030082F03AtanValue.hi = N3.frac (1704076884865) (1099511627776) := rfl
  have hInt38 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((487905742399 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (213027835455 : Int) * 274877906944 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G030082F03LogValue.lo) - (1 : Rat)) = N3.frac (213027835455) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (200585915790318445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (11027327338977634748167356416000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1183242700714408727061 : Int) * (213027835455 : Int) * (11027327338977634748167356416000 : Int) = (50412726270223774651193342749551 : Int) * 200585915790318445000 * 274877906944 := rfl
  have hBridge47 : (q11EdgeS001G030082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G030082F03LogValue.lo) - (1 : Rat))) = N3.frac (50412726270223774651193342749551) (11027327338977634748167356416000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (40117183158063689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (344603979343051085880229888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (4957903586000000 : Int) * (1704076884863 : Int) * (344603979343051085880229888 : Int) = (66005069517827943896234375 : Int) * 40117183158063689 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS001G030082Y * q11EdgeS001G030082F03AtanValue.lo) = N3.frac (66005069517827943896234375) (344603979343051085880229888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (11027327338977634748167356416000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (344603979343051085880229888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (11027327338977634748167356416000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((50412726270223774651193342749551 : Int) * 344603979343051085880229888 + (66005069517827943896234375 : Int) * 11027327338977634748167356416000) * (11027327338977634748167356416000 : Int) = (52524888494794268855872842749551 : Int) * 11027327338977634748167356416000 * 344603979343051085880229888 := rfl
  have hBridge57 : ((q11EdgeS001G030082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G030082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS001G030082Y * q11EdgeS001G030082F03AtanValue.lo)) = N3.frac (52524888494794268855872842749551) (11027327338977634748167356416000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1951622969597 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (852111341821 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G030082F03LogValue.hi) - (1 : Rat)) = N3.frac (852111341821) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (200585915790318445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (220546546779552694963347128320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (1183242700714408727061 : Int) * (852111341821 : Int) * (220546546779552694963347128320000 : Int) = (1008254525405658735724581263718081 : Int) * 200585915790318445000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS001G030082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G030082F03LogValue.hi) - (1 : Rat))) = N3.frac (1008254525405658735724581263718081) (220546546779552694963347128320000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (40117183158063689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (344603979343051085880229888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (4957903586000000 : Int) * (1704076884865 : Int) * (344603979343051085880229888 : Int) = (66005069517905411139765625 : Int) * 40117183158063689 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS001G030082Y * q11EdgeS001G030082F03AtanValue.hi) = N3.frac (66005069517905411139765625) (344603979343051085880229888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (220546546779552694963347128320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (344603979343051085880229888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (220546546779552694963347128320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((1008254525405658735724581263718081 : Int) * 344603979343051085880229888 + (66005069517905411139765625 : Int) * 220546546779552694963347128320000) * (220546546779552694963347128320000 : Int) = (1050497769897118198854031263718081 : Int) * 220546546779552694963347128320000 * 344603979343051085880229888 := rfl
  have hBridge77 : ((q11EdgeS001G030082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G030082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS001G030082Y * q11EdgeS001G030082F03AtanValue.hi)) = N3.frac (1050497769897118198854031263718081) (220546546779552694963347128320000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (11027327338977634748167356416000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (5237146216158 : Int) * 11027327338977634748167356416000 ≤ (52524888494794268855872842749551 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1754202403280589843135333400576 rfl
  have hInt80 : (52524888494794268855872842749551 : Int) * 1099511627776 < ((5237146216158 : Int)+1) * 11027327338977634748167356416000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9273124935697044905032023015423 rfl
  have hBridge81 : (rdn ((q11EdgeS001G030082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G030082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS001G030082Y * q11EdgeS001G030082F03AtanValue.lo))) = N3.frac (5237146216158) 1099511627776 := root129_rdn_cert (5237146216158 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (220546546779552694963347128320000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((5237146216165 : Int)-1) * 220546546779552694963347128320000 < (1050497769897118198854031263718081 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 67306601726858840718204108537855 rfl
  have hInt84 : (1050497769897118198854031263718081 : Int) * 1099511627776 ≤ (5237146216165 : Int) * 220546546779552694963347128320000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 153239945052693854245143019782144 rfl
  have hBridge85 : (rup ((q11EdgeS001G030082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G030082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS001G030082Y * q11EdgeS001G030082F03AtanValue.hi))) = N3.frac (5237146216165) 1099511627776 := root129_rup_cert (5237146216165 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G030082F03.g.lo = N3.frac (2618573108079) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (5237146216158 : Int) * 549755813888 = (2618573108079 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G030082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G030082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS001G030082Y * q11EdgeS001G030082F03AtanValue.lo))) = q11EdgeS001G030082F03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G030082F03.g.hi = N3.frac (5237146216165) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (5237146216165 : Int) * 1099511627776 = (5237146216165 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G030082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G030082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS001G030082Y * q11EdgeS001G030082F03AtanValue.hi))) = q11EdgeS001G030082F03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G030082F03.l.lo = N3.frac (487905742399) (274877906944) := rfl
  have hInt97 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (487905742399 : Int) * 274877906944 = (487905742399 : Int) * 274877906944 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G030082F03LogValue.lo) = q11EdgeS001G030082F03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G030082F03.l.hi = N3.frac (1951622969597) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1951622969597 : Int) * 1099511627776 = (1951622969597 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G030082F03LogValue.hi) = q11EdgeS001G030082F03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G030082F03.a.lo = N3.frac (1704076884863) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1704076884863 : Int) * 1099511627776 = (1704076884863 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS001G030082F03AtanValue.lo = q11EdgeS001G030082F03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G030082F03.a.hi = N3.frac (1704076884865) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1704076884865 : Int) * 1099511627776 = (1704076884865 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS001G030082F03AtanValue.hi = q11EdgeS001G030082F03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G030082F03_exact : edge (q11EdgeS001G030082X + frequencyEdge 3) q11EdgeS001G030082Y = q11EdgeS001G030082F03 := by
  rw [q11EdgeS001G030082F03U_exact]
  exact q11EdgeS001G030082F03AtU_exact

end Li2Lean.P0.Q11Data
end
