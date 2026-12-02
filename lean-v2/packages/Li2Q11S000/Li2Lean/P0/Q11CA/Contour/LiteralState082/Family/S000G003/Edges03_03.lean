/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S000G003.Coordinates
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
def q11EdgeS000G003082P03U : Rat := ((2226743017002966190599 : Rat) / 1250009007994109661250)
def q11EdgeS000G003082P03LogArgument : Rat := ((4958443512298860270608243642652669595978801 : Rat) / 1562522520066418111004691776090589751562500)
def q11EdgeS000G003082P03AtanArgument : Rat := ((2226743017002966190599 : Rat) / 7684303962500000000)
theorem q11EdgeS000G003082P03U_exact : q11EdgeS000G003082X - pinnedEdge 3 = q11EdgeS000G003082P03U := by
  have hBridge1 : q11EdgeS000G003082X = N3.frac (12031994587997138915521) (5000036031976438645000) := rfl
  have hBridge2 : pinnedEdge 3 = N3.frac (20) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5000036031976438645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1250009007994109661250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12031994587997138915521 : Int) * 32 - (20 : Int) * 5000036031976438645000) * (1250009007994109661250 : Int) = (2226743017002966190599 : Int) * 5000036031976438645000 * 32 := rfl
  have hBridge7 : (q11EdgeS000G003082X - pinnedEdge 3) = N3.frac (2226743017002966190599) (1250009007994109661250) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G003082P03U = N3.frac (2226743017002966190599) (1250009007994109661250) := rfl
  have hInt9 : (1250009007994109661250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1250009007994109661250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2226743017002966190599 : Int) * 1250009007994109661250 = (2226743017002966190599 : Int) * 1250009007994109661250 := rfl
  have hBridge12 : (q11EdgeS000G003082X - pinnedEdge 3) = q11EdgeS000G003082P03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G003082P03LogArgument_exact : q11EdgeS000G003082P03U ^ 2 + q11EdgeS000G003082Y ^ 2 = q11EdgeS000G003082P03LogArgument := by
  have hBridge1 : q11EdgeS000G003082P03U = N3.frac (2226743017002966190599) (1250009007994109661250) := rfl
  have hInt2 : (1250009007994109661250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1250009007994109661250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1562522520066418111004691776090589751562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2226743017002966190599 : Int) * (2226743017002966190599 : Int) * (1562522520066418111004691776090589751562500 : Int) = (4958384463771472177406837392652669595978801 : Int) * 1250009007994109661250 * 1250009007994109661250 := rfl
  have hBridge6 : (q11EdgeS000G003082P03U * q11EdgeS000G003082P03U) = N3.frac (4958384463771472177406837392652669595978801) (1562522520066418111004691776090589751562500) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G003082P03U ^ 2) = (q11EdgeS000G003082P03U * q11EdgeS000G003082P03U) := pow_two q11EdgeS000G003082P03U
  have hBridge8 : (q11EdgeS000G003082P03U ^ 2) = N3.frac (4958384463771472177406837392652669595978801) (1562522520066418111004691776090589751562500) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G003082Y = N3.frac (6147443170000000) (1000007206395287729) := rfl
  have hInt10 : (1000007206395287729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1000007206395287729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1000014412842507591043002736697977441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6147443170000000 : Int) * (6147443170000000 : Int) * (1000014412842507591043002736697977441 : Int) = (37791057528379648900000000000000 : Int) * 1000007206395287729 * 1000007206395287729 := rfl
  have hBridge14 : (q11EdgeS000G003082Y * q11EdgeS000G003082Y) = N3.frac (37791057528379648900000000000000) (1000014412842507591043002736697977441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS000G003082Y ^ 2) = (q11EdgeS000G003082Y * q11EdgeS000G003082Y) := pow_two q11EdgeS000G003082Y
  have hBridge16 : (q11EdgeS000G003082Y ^ 2) = N3.frac (37791057528379648900000000000000) (1000014412842507591043002736697977441) := hBridge15.trans hBridge14
  have hInt17 : (1562522520066418111004691776090589751562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1000014412842507591043002736697977441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1562522520066418111004691776090589751562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((4958384463771472177406837392652669595978801 : Int) * 1000014412842507591043002736697977441 + (37791057528379648900000000000000 : Int) * 1562522520066418111004691776090589751562500) * (1562522520066418111004691776090589751562500 : Int) = (4958443512298860270608243642652669595978801 : Int) * 1562522520066418111004691776090589751562500 * 1000014412842507591043002736697977441 := rfl
  have hBridge21 : ((q11EdgeS000G003082P03U ^ 2) + (q11EdgeS000G003082Y ^ 2)) = N3.frac (4958443512298860270608243642652669595978801) (1562522520066418111004691776090589751562500) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G003082P03LogArgument = N3.frac (4958443512298860270608243642652669595978801) (1562522520066418111004691776090589751562500) := rfl
  have hInt23 : (1562522520066418111004691776090589751562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1562522520066418111004691776090589751562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4958443512298860270608243642652669595978801 : Int) * 1562522520066418111004691776090589751562500 = (4958443512298860270608243642652669595978801 : Int) * 1562522520066418111004691776090589751562500 := rfl
  have hBridge26 : ((q11EdgeS000G003082P03U ^ 2) + (q11EdgeS000G003082Y ^ 2)) = q11EdgeS000G003082P03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G003082P03AtanArgument_exact : q11EdgeS000G003082P03U / q11EdgeS000G003082Y = q11EdgeS000G003082P03AtanArgument := by
  have hBridge1 : q11EdgeS000G003082P03U = N3.frac (2226743017002966190599) (1250009007994109661250) := rfl
  have hBridge2 : q11EdgeS000G003082Y = N3.frac (6147443170000000) (1000007206395287729) := rfl
  have hInt3 : (1250009007994109661250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1000007206395287729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (7684303962500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6147443170000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (2226743017002966190599 : Int) * 1000007206395287729 * (7684303962500000000 : Int) = (2226743017002966190599 : Int) * 1250009007994109661250 * (6147443170000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G003082P03U / q11EdgeS000G003082Y) = N3.frac (2226743017002966190599) (7684303962500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G003082P03AtanArgument = N3.frac (2226743017002966190599) (7684303962500000000) := rfl
  have hInt10 : (7684303962500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (7684303962500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2226743017002966190599 : Int) * 7684303962500000000 = (2226743017002966190599 : Int) * 7684303962500000000 := rfl
  have hBridge13 : (q11EdgeS000G003082P03U / q11EdgeS000G003082Y) = q11EdgeS000G003082P03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G003082P03LogK : Int := 2
def q11EdgeS000G003082P03LogDown : Rat := ((872286035469 : Rat) / 1099511627776)
def q11EdgeS000G003082P03LogUp : Rat := ((436143017735 : Rat) / 549755813888)
def q11EdgeS000G003082P03LogY : Rat := ((-227225592307 : Rat) / 1971797663245)
theorem q11EdgeS000G003082P03LogK_exact : logRed q11EdgeS000G003082P03LogArgument = q11EdgeS000G003082P03LogK := by
  have hBridge1 : q11EdgeS000G003082P03LogArgument = N3.frac (4958443512298860270608243642652669595978801) (1562522520066418111004691776090589751562500) := rfl
  have hInt2 : (1562522520066418111004691776090589751562500 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (764183012086782926572270705537359586148701 : Int) * 4958443512298860270608243642652669595978801 + (-2425026359511058218262235155247880039784179 : Int) * 1562522520066418111004691776090589751562500 = 1 := rfl
  have hBridge4 : q11EdgeS000G003082P03LogArgument.num = (4958443512298860270608243642652669595978801 : Int) ∧ q11EdgeS000G003082P03LogArgument.den = (1562522520066418111004691776090589751562500 : Nat) := N3.canonical hInt2 (764183012086782926572270705537359586148701) (-2425026359511058218262235155247880039784179) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 141 ≤ 4958443512298860270608243642652669595978801 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (4958443512298860270608243642652669595978801 : Nat) < 2 ^ (141 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 4958443512298860270608243642652669595978801 = 141 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1562522520066418111004691776090589751562500 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1562522520066418111004691776090589751562500 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1562522520066418111004691776090589751562500 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (1562522520066418111004691776090589751562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3125045040132836222009383552181179503125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4958443512298860270608243642652669595978801 : Int) * 1 * (3125045040132836222009383552181179503125000 : Int) = (4958443512298860270608243642652669595978801 : Int) * 1562522520066418111004691776090589751562500 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS000G003082P03LogArgument / pow2z (1 : Int)) = N3.frac (4958443512298860270608243642652669595978801) (3125045040132836222009383552181179503125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (3125045040132836222009383552181179503125000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3125045040132836222009383552181179503124999 rfl
  have hInt41 : (4 : Int) * 3125045040132836222009383552181179503125000 < (4958443512298860270608243642652669595978801 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2375150376365235923787196719233290775436402 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS000G003082P03LogArgument / pow2z (1 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (141 : Int) - 140 = 1 := rfl
  have he : (Nat.log2 q11EdgeS000G003082P03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G003082P03LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 4958443512298860270608243642652669595978801 : Int) - (Nat.log2 1562522520066418111004691776090589751562500 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS000G003082P03LogArgument (1) he hBridge42
theorem q11EdgeS000G003082P03LogDown_exact : rdn (q11EdgeS000G003082P03LogArgument / pow2z q11EdgeS000G003082P03LogK) = q11EdgeS000G003082P03LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G003082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G003082P03LogK]
  have hBridge8 : pow2z q11EdgeS000G003082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G003082P03LogArgument = N3.frac (4958443512298860270608243642652669595978801) (1562522520066418111004691776090589751562500) := rfl
  have hInt10 : (1562522520066418111004691776090589751562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6250090080265672444018767104362359006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4958443512298860270608243642652669595978801 : Int) * 1 * (6250090080265672444018767104362359006250000 : Int) = (4958443512298860270608243642652669595978801 : Int) * 1562522520066418111004691776090589751562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G003082P03LogArgument / pow2z q11EdgeS000G003082P03LogK) = N3.frac (4958443512298860270608243642652669595978801) (6250090080265672444018767104362359006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6250090080265672444018767104362359006250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (872286035469 : Int) * 6250090080265672444018767104362359006250000 ≤ (4958443512298860270608243642652669595978801 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3999121479555617839965297312256658817526576 rfl
  have hInt18 : (4958443512298860270608243642652669595978801 : Int) * 1099511627776 < ((872286035469 : Int)+1) * 6250090080265672444018767104362359006250000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2250968600710054604053469792105700188723423 rfl
  have hBridge19 : (rdn (q11EdgeS000G003082P03LogArgument / pow2z q11EdgeS000G003082P03LogK)) = N3.frac (872286035469) 1099511627776 := root129_rdn_cert (872286035469 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G003082P03LogDown = N3.frac (872286035469) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (872286035469 : Int) * 1099511627776 = (872286035469 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G003082P03LogArgument / pow2z q11EdgeS000G003082P03LogK)) = q11EdgeS000G003082P03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G003082P03LogUp_exact : rup (q11EdgeS000G003082P03LogArgument / pow2z q11EdgeS000G003082P03LogK) = q11EdgeS000G003082P03LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G003082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G003082P03LogK]
  have hBridge8 : pow2z q11EdgeS000G003082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G003082P03LogArgument = N3.frac (4958443512298860270608243642652669595978801) (1562522520066418111004691776090589751562500) := rfl
  have hInt10 : (1562522520066418111004691776090589751562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6250090080265672444018767104362359006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4958443512298860270608243642652669595978801 : Int) * 1 * (6250090080265672444018767104362359006250000 : Int) = (4958443512298860270608243642652669595978801 : Int) * 1562522520066418111004691776090589751562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G003082P03LogArgument / pow2z q11EdgeS000G003082P03LogK) = N3.frac (4958443512298860270608243642652669595978801) (6250090080265672444018767104362359006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6250090080265672444018767104362359006250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((872286035470 : Int)-1) * 6250090080265672444018767104362359006250000 < (4958443512298860270608243642652669595978801 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3999121479555617839965297312256658817526575 rfl
  have hInt18 : (4958443512298860270608243642652669595978801 : Int) * 1099511627776 ≤ (872286035470 : Int) * 6250090080265672444018767104362359006250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2250968600710054604053469792105700188723424 rfl
  have hBridge19 : (rup (q11EdgeS000G003082P03LogArgument / pow2z q11EdgeS000G003082P03LogK)) = N3.frac (872286035470) 1099511627776 := root129_rup_cert (872286035470 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G003082P03LogUp = N3.frac (436143017735) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (872286035470 : Int) * 549755813888 = (436143017735 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G003082P03LogArgument / pow2z q11EdgeS000G003082P03LogK)) = q11EdgeS000G003082P03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G003082P03LogY_exact : logCoordinate q11EdgeS000G003082P03LogDown = q11EdgeS000G003082P03LogY := by
  have hBridge1 : q11EdgeS000G003082P03LogDown = N3.frac (872286035469) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((872286035469 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-227225592307 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS000G003082P03LogDown - (1 : Rat)) = N3.frac (-227225592307) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((872286035469 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1971797663245 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS000G003082P03LogDown + (1 : Rat)) = N3.frac (1971797663245) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1971797663245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1971797663245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-227225592307 : Int) * 1099511627776 * (1971797663245 : Int) = (-227225592307 : Int) * 1099511627776 * (1971797663245 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G003082P03LogDown - (1 : Rat)) / (q11EdgeS000G003082P03LogDown + (1 : Rat))) = N3.frac (-227225592307) (1971797663245) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G003082P03LogDown = ((q11EdgeS000G003082P03LogDown - (1 : Rat)) / (q11EdgeS000G003082P03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G003082P03LogDown = N3.frac (-227225592307) (1971797663245) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G003082P03LogY = N3.frac (-227225592307) (1971797663245) := rfl
  have hInt23 : (1971797663245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1971797663245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-227225592307 : Int) * 1971797663245 = (-227225592307 : Int) * 1971797663245 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G003082P03LogDown = q11EdgeS000G003082P03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G003082P03LogH0 : Rat := ((88347093127636650585321864727202051564512991210645913318403491247105570212724714280725216076916113191998930217384710994136516 : Rat) / 87954622833083758151972974809490385306625867918687016839130103430837335494928375311171957685484057909888836260111465810546875)
def q11EdgeS000G003082P03LogH1 : Rat := ((7601377533483743929496314758111360521732786003063524231675437070229912791192292422651505583164000609 : Rat) / 22622155088146405567078072010903936588525026338555662388940477235600606181499157115781217191913671875)
def q11EdgeS000G003082P03LogH2 : Rat := ((1174848808374163263718743323367377334302822822733084540921758661206433706016 : Rat) / 5818476441009206843475813872501424069191667165933836296354808706324507796875)
def q11EdgeS000G003082P03LogH3 : Rat := ((1512152210847224547434181208133955612167196702855263 : Rat) / 10475689682908625248501806827513470161824904874933125)
def q11EdgeS000G003082P03LogH4 : Rat := ((43232529500756269461470516 : Rat) / 384910616453065799969072475)
def q11EdgeS000G003082P03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G003082P03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G003082P03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G003082P03LogP1 : Rat := ((51631469799266977582249 : Rat) / 3887986024778442423930025)
def q11EdgeS000G003082P03LogP2 : Rat := ((2665808673632617990350869841025325521559898001 : Rat) / 15116435328872475106063213315315252758766096500625)
def q11EdgeS000G003082P03LogP3 : Rat := ((137639620023286474544529859477407122301914829407076228290342028184249 : Rat) / 58772489303123301449250645176782061304966335009432689862169784912368765625)
def q11EdgeS000G003082P03LogP4 : Rat := ((7106535884414897980146563792314461223330480746553311226441844329216456540477852813523796001 : Rat) / 228506617051983894616950222332362995843687134732885478676166436723238446277769263795769870625390625)
def q11EdgeS000G003082P03LogP5 : Rat := ((366920892893574845616190258419246536167281670287142096512701383285019561761496919329580811940753939105375674786249 : Rat) / 888430533667512708605787624338286720268948160794818351910405085159973085807357326375474320055394524342311477374863291015625)
def q11EdgeS000G003082P03LogP6 : Rat := ((18944665000154683015439785770960466924259521728191061609468920269504880941842095815256544998150608863368094067368037195687240667891694001 : Rat) / 3454205498885742892023271085283931793444875291870856808815009188229708512974083322178420850244790351389584128147740404749251256922514488086181640625)
theorem q11EdgeS000G003082P03LogH6_exact : hsum (q11EdgeS000G003082P03LogY ^ 2) 6 0 = q11EdgeS000G003082P03LogH6 := by
  have hBridge1 : q11EdgeS000G003082P03LogY = N3.frac (-227225592307) (1971797663245) := rfl
  have hInt2 : (1971797663245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1971797663245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3887986024778442423930025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-227225592307 : Int) * (-227225592307 : Int) * (3887986024778442423930025 : Int) = (51631469799266977582249 : Int) * 1971797663245 * 1971797663245 := rfl
  have hBridge6 : (q11EdgeS000G003082P03LogY * q11EdgeS000G003082P03LogY) = N3.frac (51631469799266977582249) (3887986024778442423930025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G003082P03LogY ^ 2) = (q11EdgeS000G003082P03LogY * q11EdgeS000G003082P03LogY) := pow_two q11EdgeS000G003082P03LogY
  have hBridge8 : (q11EdgeS000G003082P03LogY ^ 2) = N3.frac (51631469799266977582249) (3887986024778442423930025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G003082P03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G003082P03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G003082P03LogH5_exact : hsum (q11EdgeS000G003082P03LogY ^ 2) 5 1 = q11EdgeS000G003082P03LogH5 := by
  have hBridge1 : q11EdgeS000G003082P03LogY = N3.frac (-227225592307) (1971797663245) := rfl
  have hInt2 : (1971797663245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1971797663245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3887986024778442423930025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-227225592307 : Int) * (-227225592307 : Int) * (3887986024778442423930025 : Int) = (51631469799266977582249 : Int) * 1971797663245 * 1971797663245 := rfl
  have hBridge6 : (q11EdgeS000G003082P03LogY * q11EdgeS000G003082P03LogY) = N3.frac (51631469799266977582249) (3887986024778442423930025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G003082P03LogY ^ 2) = (q11EdgeS000G003082P03LogY * q11EdgeS000G003082P03LogY) := pow_two q11EdgeS000G003082P03LogY
  have hBridge8 : (q11EdgeS000G003082P03LogY ^ 2) = N3.frac (51631469799266977582249) (3887986024778442423930025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G003082P03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G003082P03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3887986024778442423930025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (51631469799266977582249 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3887986024778442423930025 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G003082P03LogY ^ 2) * q11EdgeS000G003082P03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G003082P03LogY ^ 2) * q11EdgeS000G003082P03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G003082P03LogY ^ 2) * q11EdgeS000G003082P03LogH6)) = q11EdgeS000G003082P03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G003082P03LogY ^ 2) 5 0 q11EdgeS000G003082P03LogH6 q11EdgeS000G003082P03LogH5 q11EdgeS000G003082P03LogH6_exact hBridge32
theorem q11EdgeS000G003082P03LogH4_exact : hsum (q11EdgeS000G003082P03LogY ^ 2) 4 2 = q11EdgeS000G003082P03LogH4 := by
  have hBridge1 : q11EdgeS000G003082P03LogY = N3.frac (-227225592307) (1971797663245) := rfl
  have hInt2 : (1971797663245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1971797663245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3887986024778442423930025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-227225592307 : Int) * (-227225592307 : Int) * (3887986024778442423930025 : Int) = (51631469799266977582249 : Int) * 1971797663245 * 1971797663245 := rfl
  have hBridge6 : (q11EdgeS000G003082P03LogY * q11EdgeS000G003082P03LogY) = N3.frac (51631469799266977582249) (3887986024778442423930025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G003082P03LogY ^ 2) = (q11EdgeS000G003082P03LogY * q11EdgeS000G003082P03LogY) := pow_two q11EdgeS000G003082P03LogY
  have hBridge8 : (q11EdgeS000G003082P03LogY ^ 2) = N3.frac (51631469799266977582249) (3887986024778442423930025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G003082P03LogH4 = N3.frac (43232529500756269461470516) (384910616453065799969072475) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G003082P03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3887986024778442423930025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (42767846272562866663230275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (51631469799266977582249 : Int) * (1 : Int) * (42767846272562866663230275 : Int) = (51631469799266977582249 : Int) * 3887986024778442423930025 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G003082P03LogY ^ 2) * q11EdgeS000G003082P03LogH5) = N3.frac (51631469799266977582249) (42767846272562866663230275) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (42767846272562866663230275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (384910616453065799969072475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 42767846272562866663230275 + (51631469799266977582249 : Int) * 9) * (384910616453065799969072475 : Int) = (43232529500756269461470516 : Int) * 9 * 42767846272562866663230275 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G003082P03LogY ^ 2) * q11EdgeS000G003082P03LogH5)) = N3.frac (43232529500756269461470516) (384910616453065799969072475) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (384910616453065799969072475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (384910616453065799969072475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (43232529500756269461470516 : Int) * 384910616453065799969072475 = (43232529500756269461470516 : Int) * 384910616453065799969072475 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G003082P03LogY ^ 2) * q11EdgeS000G003082P03LogH5)) = q11EdgeS000G003082P03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G003082P03LogY ^ 2) 4 1 q11EdgeS000G003082P03LogH5 q11EdgeS000G003082P03LogH4 q11EdgeS000G003082P03LogH5_exact hBridge32
theorem q11EdgeS000G003082P03LogH3_exact : hsum (q11EdgeS000G003082P03LogY ^ 2) 3 3 = q11EdgeS000G003082P03LogH3 := by
  have hBridge1 : q11EdgeS000G003082P03LogY = N3.frac (-227225592307) (1971797663245) := rfl
  have hInt2 : (1971797663245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1971797663245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3887986024778442423930025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-227225592307 : Int) * (-227225592307 : Int) * (3887986024778442423930025 : Int) = (51631469799266977582249 : Int) * 1971797663245 * 1971797663245 := rfl
  have hBridge6 : (q11EdgeS000G003082P03LogY * q11EdgeS000G003082P03LogY) = N3.frac (51631469799266977582249) (3887986024778442423930025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G003082P03LogY ^ 2) = (q11EdgeS000G003082P03LogY * q11EdgeS000G003082P03LogY) := pow_two q11EdgeS000G003082P03LogY
  have hBridge8 : (q11EdgeS000G003082P03LogY ^ 2) = N3.frac (51631469799266977582249) (3887986024778442423930025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G003082P03LogH3 = N3.frac (1512152210847224547434181208133955612167196702855263) (10475689682908625248501806827513470161824904874933125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G003082P03LogH4 = N3.frac (43232529500756269461470516) (384910616453065799969072475) := rfl
  have hInt19 : (3887986024778442423930025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (384910616453065799969072475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1496527097558375035500258118216210023117843553561875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (51631469799266977582249 : Int) * (43232529500756269461470516 : Int) * (1496527097558375035500258118216210023117843553561875 : Int) = (2232159041264215990560441416820798435621878470484 : Int) * 3887986024778442423930025 * 384910616453065799969072475 := rfl
  have hBridge23 : ((q11EdgeS000G003082P03LogY ^ 2) * q11EdgeS000G003082P03LogH4) = N3.frac (2232159041264215990560441416820798435621878470484) (1496527097558375035500258118216210023117843553561875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1496527097558375035500258118216210023117843553561875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (10475689682908625248501806827513470161824904874933125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1496527097558375035500258118216210023117843553561875 + (2232159041264215990560441416820798435621878470484 : Int) * 7) * (10475689682908625248501806827513470161824904874933125 : Int) = (1512152210847224547434181208133955612167196702855263 : Int) * 7 * 1496527097558375035500258118216210023117843553561875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G003082P03LogY ^ 2) * q11EdgeS000G003082P03LogH4)) = N3.frac (1512152210847224547434181208133955612167196702855263) (10475689682908625248501806827513470161824904874933125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (10475689682908625248501806827513470161824904874933125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (10475689682908625248501806827513470161824904874933125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1512152210847224547434181208133955612167196702855263 : Int) * 10475689682908625248501806827513470161824904874933125 = (1512152210847224547434181208133955612167196702855263 : Int) * 10475689682908625248501806827513470161824904874933125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G003082P03LogY ^ 2) * q11EdgeS000G003082P03LogH4)) = q11EdgeS000G003082P03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G003082P03LogY ^ 2) 3 2 q11EdgeS000G003082P03LogH4 q11EdgeS000G003082P03LogH3 q11EdgeS000G003082P03LogH4_exact hBridge32
theorem q11EdgeS000G003082P03LogH2_exact : hsum (q11EdgeS000G003082P03LogY ^ 2) 2 4 = q11EdgeS000G003082P03LogH2 := by
  have hBridge1 : q11EdgeS000G003082P03LogY = N3.frac (-227225592307) (1971797663245) := rfl
  have hInt2 : (1971797663245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1971797663245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3887986024778442423930025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-227225592307 : Int) * (-227225592307 : Int) * (3887986024778442423930025 : Int) = (51631469799266977582249 : Int) * 1971797663245 * 1971797663245 := rfl
  have hBridge6 : (q11EdgeS000G003082P03LogY * q11EdgeS000G003082P03LogY) = N3.frac (51631469799266977582249) (3887986024778442423930025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G003082P03LogY ^ 2) = (q11EdgeS000G003082P03LogY * q11EdgeS000G003082P03LogY) := pow_two q11EdgeS000G003082P03LogY
  have hBridge8 : (q11EdgeS000G003082P03LogY ^ 2) = N3.frac (51631469799266977582249) (3887986024778442423930025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G003082P03LogH2 = N3.frac (1174848808374163263718743323367377334302822822733084540921758661206433706016) (5818476441009206843475813872501424069191667165933836296354808706324507796875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G003082P03LogH3 = N3.frac (1512152210847224547434181208133955612167196702855263) (10475689682908625248501806827513470161824904874933125) := rfl
  have hInt19 : (3887986024778442423930025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (10475689682908625248501806827513470161824904874933125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5818476441009206843475813872501424069191667165933836296354808706324507796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (51631469799266977582249 : Int) * (1512152210847224547434181208133955612167196702855263 : Int) * (5818476441009206843475813872501424069191667165933836296354808706324507796875 : Int) = (11153520172321895023580548867092520464489389546317281650796919941532146641 : Int) * 3887986024778442423930025 * 10475689682908625248501806827513470161824904874933125 := rfl
  have hBridge23 : ((q11EdgeS000G003082P03LogY ^ 2) * q11EdgeS000G003082P03LogH3) = N3.frac (11153520172321895023580548867092520464489389546317281650796919941532146641) (5818476441009206843475813872501424069191667165933836296354808706324507796875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5818476441009206843475813872501424069191667165933836296354808706324507796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5818476441009206843475813872501424069191667165933836296354808706324507796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 5818476441009206843475813872501424069191667165933836296354808706324507796875 + (11153520172321895023580548867092520464489389546317281650796919941532146641 : Int) * 5) * (5818476441009206843475813872501424069191667165933836296354808706324507796875 : Int) = (1174848808374163263718743323367377334302822822733084540921758661206433706016 : Int) * 5 * 5818476441009206843475813872501424069191667165933836296354808706324507796875 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G003082P03LogY ^ 2) * q11EdgeS000G003082P03LogH3)) = N3.frac (1174848808374163263718743323367377334302822822733084540921758661206433706016) (5818476441009206843475813872501424069191667165933836296354808706324507796875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5818476441009206843475813872501424069191667165933836296354808706324507796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5818476441009206843475813872501424069191667165933836296354808706324507796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1174848808374163263718743323367377334302822822733084540921758661206433706016 : Int) * 5818476441009206843475813872501424069191667165933836296354808706324507796875 = (1174848808374163263718743323367377334302822822733084540921758661206433706016 : Int) * 5818476441009206843475813872501424069191667165933836296354808706324507796875 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G003082P03LogY ^ 2) * q11EdgeS000G003082P03LogH3)) = q11EdgeS000G003082P03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G003082P03LogY ^ 2) 2 3 q11EdgeS000G003082P03LogH3 q11EdgeS000G003082P03LogH2 q11EdgeS000G003082P03LogH3_exact hBridge32
theorem q11EdgeS000G003082P03LogH1_exact : hsum (q11EdgeS000G003082P03LogY ^ 2) 1 5 = q11EdgeS000G003082P03LogH1 := by
  have hBridge1 : q11EdgeS000G003082P03LogY = N3.frac (-227225592307) (1971797663245) := rfl
  have hInt2 : (1971797663245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1971797663245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3887986024778442423930025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-227225592307 : Int) * (-227225592307 : Int) * (3887986024778442423930025 : Int) = (51631469799266977582249 : Int) * 1971797663245 * 1971797663245 := rfl
  have hBridge6 : (q11EdgeS000G003082P03LogY * q11EdgeS000G003082P03LogY) = N3.frac (51631469799266977582249) (3887986024778442423930025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G003082P03LogY ^ 2) = (q11EdgeS000G003082P03LogY * q11EdgeS000G003082P03LogY) := pow_two q11EdgeS000G003082P03LogY
  have hBridge8 : (q11EdgeS000G003082P03LogY ^ 2) = N3.frac (51631469799266977582249) (3887986024778442423930025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G003082P03LogH1 = N3.frac (7601377533483743929496314758111360521732786003063524231675437070229912791192292422651505583164000609) (22622155088146405567078072010903936588525026338555662388940477235600606181499157115781217191913671875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G003082P03LogH2 = N3.frac (1174848808374163263718743323367377334302822822733084540921758661206433706016) (5818476441009206843475813872501424069191667165933836296354808706324507796875) := rfl
  have hInt19 : (3887986024778442423930025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5818476441009206843475813872501424069191667165933836296354808706324507796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (22622155088146405567078072010903936588525026338555662388940477235600606181499157115781217191913671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (51631469799266977582249 : Int) * (1174848808374163263718743323367377334302822822733084540921758661206433706016 : Int) * (22622155088146405567078072010903936588525026338555662388940477235600606181499157115781217191913671875 : Int) = (60659170768275407136957421143381658891110556878303435361944658363044064025906717391099852526109984 : Int) * 3887986024778442423930025 * 5818476441009206843475813872501424069191667165933836296354808706324507796875 := rfl
  have hBridge23 : ((q11EdgeS000G003082P03LogY ^ 2) * q11EdgeS000G003082P03LogH2) = N3.frac (60659170768275407136957421143381658891110556878303435361944658363044064025906717391099852526109984) (22622155088146405567078072010903936588525026338555662388940477235600606181499157115781217191913671875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (22622155088146405567078072010903936588525026338555662388940477235600606181499157115781217191913671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (22622155088146405567078072010903936588525026338555662388940477235600606181499157115781217191913671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 22622155088146405567078072010903936588525026338555662388940477235600606181499157115781217191913671875 + (60659170768275407136957421143381658891110556878303435361944658363044064025906717391099852526109984 : Int) * 3) * (22622155088146405567078072010903936588525026338555662388940477235600606181499157115781217191913671875 : Int) = (7601377533483743929496314758111360521732786003063524231675437070229912791192292422651505583164000609 : Int) * 3 * 22622155088146405567078072010903936588525026338555662388940477235600606181499157115781217191913671875 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G003082P03LogY ^ 2) * q11EdgeS000G003082P03LogH2)) = N3.frac (7601377533483743929496314758111360521732786003063524231675437070229912791192292422651505583164000609) (22622155088146405567078072010903936588525026338555662388940477235600606181499157115781217191913671875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (22622155088146405567078072010903936588525026338555662388940477235600606181499157115781217191913671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (22622155088146405567078072010903936588525026338555662388940477235600606181499157115781217191913671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (7601377533483743929496314758111360521732786003063524231675437070229912791192292422651505583164000609 : Int) * 22622155088146405567078072010903936588525026338555662388940477235600606181499157115781217191913671875 = (7601377533483743929496314758111360521732786003063524231675437070229912791192292422651505583164000609 : Int) * 22622155088146405567078072010903936588525026338555662388940477235600606181499157115781217191913671875 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G003082P03LogY ^ 2) * q11EdgeS000G003082P03LogH2)) = q11EdgeS000G003082P03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G003082P03LogY ^ 2) 1 4 q11EdgeS000G003082P03LogH2 q11EdgeS000G003082P03LogH1 q11EdgeS000G003082P03LogH2_exact hBridge32
theorem q11EdgeS000G003082P03LogH0_exact : hsum (q11EdgeS000G003082P03LogY ^ 2) 0 6 = q11EdgeS000G003082P03LogH0 := by
  have hBridge1 : q11EdgeS000G003082P03LogY = N3.frac (-227225592307) (1971797663245) := rfl
  have hInt2 : (1971797663245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1971797663245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3887986024778442423930025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-227225592307 : Int) * (-227225592307 : Int) * (3887986024778442423930025 : Int) = (51631469799266977582249 : Int) * 1971797663245 * 1971797663245 := rfl
  have hBridge6 : (q11EdgeS000G003082P03LogY * q11EdgeS000G003082P03LogY) = N3.frac (51631469799266977582249) (3887986024778442423930025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G003082P03LogY ^ 2) = (q11EdgeS000G003082P03LogY * q11EdgeS000G003082P03LogY) := pow_two q11EdgeS000G003082P03LogY
  have hBridge8 : (q11EdgeS000G003082P03LogY ^ 2) = N3.frac (51631469799266977582249) (3887986024778442423930025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G003082P03LogH0 = N3.frac (88347093127636650585321864727202051564512991210645913318403491247105570212724714280725216076916113191998930217384710994136516) (87954622833083758151972974809490385306625867918687016839130103430837335494928375311171957685484057909888836260111465810546875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G003082P03LogH1 = N3.frac (7601377533483743929496314758111360521732786003063524231675437070229912791192292422651505583164000609) (22622155088146405567078072010903936588525026338555662388940477235600606181499157115781217191913671875) := rfl
  have hInt19 : (3887986024778442423930025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (22622155088146405567078072010903936588525026338555662388940477235600606181499157115781217191913671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (87954622833083758151972974809490385306625867918687016839130103430837335494928375311171957685484057909888836260111465810546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (51631469799266977582249 : Int) * (7601377533483743929496314758111360521732786003063524231675437070229912791192292422651505583164000609 : Int) * (87954622833083758151972974809490385306625867918687016839130103430837335494928375311171957685484057909888836260111465810546875 : Int) = (392470294552892433348889917711666257887123291958896479273387816268234717796338969553258391432055282110093957273245183589641 : Int) * 3887986024778442423930025 * 22622155088146405567078072010903936588525026338555662388940477235600606181499157115781217191913671875 := rfl
  have hBridge23 : ((q11EdgeS000G003082P03LogY ^ 2) * q11EdgeS000G003082P03LogH1) = N3.frac (392470294552892433348889917711666257887123291958896479273387816268234717796338969553258391432055282110093957273245183589641) (87954622833083758151972974809490385306625867918687016839130103430837335494928375311171957685484057909888836260111465810546875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (87954622833083758151972974809490385306625867918687016839130103430837335494928375311171957685484057909888836260111465810546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (87954622833083758151972974809490385306625867918687016839130103430837335494928375311171957685484057909888836260111465810546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 87954622833083758151972974809490385306625867918687016839130103430837335494928375311171957685484057909888836260111465810546875 + (392470294552892433348889917711666257887123291958896479273387816268234717796338969553258391432055282110093957273245183589641 : Int) * 1) * (87954622833083758151972974809490385306625867918687016839130103430837335494928375311171957685484057909888836260111465810546875 : Int) = (88347093127636650585321864727202051564512991210645913318403491247105570212724714280725216076916113191998930217384710994136516 : Int) * 1 * 87954622833083758151972974809490385306625867918687016839130103430837335494928375311171957685484057909888836260111465810546875 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G003082P03LogY ^ 2) * q11EdgeS000G003082P03LogH1)) = N3.frac (88347093127636650585321864727202051564512991210645913318403491247105570212724714280725216076916113191998930217384710994136516) (87954622833083758151972974809490385306625867918687016839130103430837335494928375311171957685484057909888836260111465810546875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (87954622833083758151972974809490385306625867918687016839130103430837335494928375311171957685484057909888836260111465810546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (87954622833083758151972974809490385306625867918687016839130103430837335494928375311171957685484057909888836260111465810546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (88347093127636650585321864727202051564512991210645913318403491247105570212724714280725216076916113191998930217384710994136516 : Int) * 87954622833083758151972974809490385306625867918687016839130103430837335494928375311171957685484057909888836260111465810546875 = (88347093127636650585321864727202051564512991210645913318403491247105570212724714280725216076916113191998930217384710994136516 : Int) * 87954622833083758151972974809490385306625867918687016839130103430837335494928375311171957685484057909888836260111465810546875 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G003082P03LogY ^ 2) * q11EdgeS000G003082P03LogH1)) = q11EdgeS000G003082P03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G003082P03LogY ^ 2) 0 5 q11EdgeS000G003082P03LogH1 q11EdgeS000G003082P03LogH0 q11EdgeS000G003082P03LogH1_exact hBridge32
theorem q11EdgeS000G003082P03LogP0_exact : (q11EdgeS000G003082P03LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G003082P03LogP0 := by
  have hBridge1 : q11EdgeS000G003082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G003082P03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G003082P03LogP1_exact : (q11EdgeS000G003082P03LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G003082P03LogP1 := by
  have hBridge1 : q11EdgeS000G003082P03LogP1 = N3.frac (51631469799266977582249) (3887986024778442423930025) := rfl
  have hBridge2 : q11EdgeS000G003082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G003082P03LogY = N3.frac (-227225592307) (1971797663245) := rfl
  have hInt4 : (1971797663245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1971797663245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3887986024778442423930025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-227225592307 : Int) * (-227225592307 : Int) * (3887986024778442423930025 : Int) = (51631469799266977582249 : Int) * 1971797663245 * 1971797663245 := rfl
  have hBridge8 : (q11EdgeS000G003082P03LogY * q11EdgeS000G003082P03LogY) = N3.frac (51631469799266977582249) (3887986024778442423930025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G003082P03LogY ^ 2) = (q11EdgeS000G003082P03LogY * q11EdgeS000G003082P03LogY) := pow_two q11EdgeS000G003082P03LogY
  have hBridge10 : (q11EdgeS000G003082P03LogY ^ 2) = N3.frac (51631469799266977582249) (3887986024778442423930025) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3887986024778442423930025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3887986024778442423930025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (51631469799266977582249 : Int) * (3887986024778442423930025 : Int) = (51631469799266977582249 : Int) * 1 * 3887986024778442423930025 := rfl
  have hBridge15 : (q11EdgeS000G003082P03LogP0 * (q11EdgeS000G003082P03LogY ^ 2)) = N3.frac (51631469799266977582249) (3887986024778442423930025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3887986024778442423930025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3887986024778442423930025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (51631469799266977582249 : Int) * 3887986024778442423930025 = (51631469799266977582249 : Int) * 3887986024778442423930025 := rfl
  have hBridge19 : (q11EdgeS000G003082P03LogP0 * (q11EdgeS000G003082P03LogY ^ 2)) = q11EdgeS000G003082P03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G003082P03LogY ^ 2) 0 q11EdgeS000G003082P03LogP0 q11EdgeS000G003082P03LogP1 q11EdgeS000G003082P03LogP0_exact hBridge19
theorem q11EdgeS000G003082P03LogP2_exact : (q11EdgeS000G003082P03LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G003082P03LogP2 := by
  have hBridge1 : q11EdgeS000G003082P03LogP2 = N3.frac (2665808673632617990350869841025325521559898001) (15116435328872475106063213315315252758766096500625) := rfl
  have hBridge2 : q11EdgeS000G003082P03LogP1 = N3.frac (51631469799266977582249) (3887986024778442423930025) := rfl
  have hBridge3 : q11EdgeS000G003082P03LogY = N3.frac (-227225592307) (1971797663245) := rfl
  have hInt4 : (1971797663245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1971797663245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3887986024778442423930025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-227225592307 : Int) * (-227225592307 : Int) * (3887986024778442423930025 : Int) = (51631469799266977582249 : Int) * 1971797663245 * 1971797663245 := rfl
  have hBridge8 : (q11EdgeS000G003082P03LogY * q11EdgeS000G003082P03LogY) = N3.frac (51631469799266977582249) (3887986024778442423930025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G003082P03LogY ^ 2) = (q11EdgeS000G003082P03LogY * q11EdgeS000G003082P03LogY) := pow_two q11EdgeS000G003082P03LogY
  have hBridge10 : (q11EdgeS000G003082P03LogY ^ 2) = N3.frac (51631469799266977582249) (3887986024778442423930025) := hBridge9.trans hBridge8
  have hInt11 : (3887986024778442423930025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3887986024778442423930025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (15116435328872475106063213315315252758766096500625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (51631469799266977582249 : Int) * (51631469799266977582249 : Int) * (15116435328872475106063213315315252758766096500625 : Int) = (2665808673632617990350869841025325521559898001 : Int) * 3887986024778442423930025 * 3887986024778442423930025 := rfl
  have hBridge15 : (q11EdgeS000G003082P03LogP1 * (q11EdgeS000G003082P03LogY ^ 2)) = N3.frac (2665808673632617990350869841025325521559898001) (15116435328872475106063213315315252758766096500625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (15116435328872475106063213315315252758766096500625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (15116435328872475106063213315315252758766096500625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2665808673632617990350869841025325521559898001 : Int) * 15116435328872475106063213315315252758766096500625 = (2665808673632617990350869841025325521559898001 : Int) * 15116435328872475106063213315315252758766096500625 := rfl
  have hBridge19 : (q11EdgeS000G003082P03LogP1 * (q11EdgeS000G003082P03LogY ^ 2)) = q11EdgeS000G003082P03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G003082P03LogY ^ 2) 1 q11EdgeS000G003082P03LogP1 q11EdgeS000G003082P03LogP2 q11EdgeS000G003082P03LogP1_exact hBridge19
theorem q11EdgeS000G003082P03LogP3_exact : (q11EdgeS000G003082P03LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G003082P03LogP3 := by
  have hBridge1 : q11EdgeS000G003082P03LogP3 = N3.frac (137639620023286474544529859477407122301914829407076228290342028184249) (58772489303123301449250645176782061304966335009432689862169784912368765625) := rfl
  have hBridge2 : q11EdgeS000G003082P03LogP2 = N3.frac (2665808673632617990350869841025325521559898001) (15116435328872475106063213315315252758766096500625) := rfl
  have hBridge3 : q11EdgeS000G003082P03LogY = N3.frac (-227225592307) (1971797663245) := rfl
  have hInt4 : (1971797663245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1971797663245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3887986024778442423930025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-227225592307 : Int) * (-227225592307 : Int) * (3887986024778442423930025 : Int) = (51631469799266977582249 : Int) * 1971797663245 * 1971797663245 := rfl
  have hBridge8 : (q11EdgeS000G003082P03LogY * q11EdgeS000G003082P03LogY) = N3.frac (51631469799266977582249) (3887986024778442423930025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G003082P03LogY ^ 2) = (q11EdgeS000G003082P03LogY * q11EdgeS000G003082P03LogY) := pow_two q11EdgeS000G003082P03LogY
  have hBridge10 : (q11EdgeS000G003082P03LogY ^ 2) = N3.frac (51631469799266977582249) (3887986024778442423930025) := hBridge9.trans hBridge8
  have hInt11 : (15116435328872475106063213315315252758766096500625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3887986024778442423930025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (58772489303123301449250645176782061304966335009432689862169784912368765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2665808673632617990350869841025325521559898001 : Int) * (51631469799266977582249 : Int) * (58772489303123301449250645176782061304966335009432689862169784912368765625 : Int) = (137639620023286474544529859477407122301914829407076228290342028184249 : Int) * 15116435328872475106063213315315252758766096500625 * 3887986024778442423930025 := rfl
  have hBridge15 : (q11EdgeS000G003082P03LogP2 * (q11EdgeS000G003082P03LogY ^ 2)) = N3.frac (137639620023286474544529859477407122301914829407076228290342028184249) (58772489303123301449250645176782061304966335009432689862169784912368765625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (58772489303123301449250645176782061304966335009432689862169784912368765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (58772489303123301449250645176782061304966335009432689862169784912368765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (137639620023286474544529859477407122301914829407076228290342028184249 : Int) * 58772489303123301449250645176782061304966335009432689862169784912368765625 = (137639620023286474544529859477407122301914829407076228290342028184249 : Int) * 58772489303123301449250645176782061304966335009432689862169784912368765625 := rfl
  have hBridge19 : (q11EdgeS000G003082P03LogP2 * (q11EdgeS000G003082P03LogY ^ 2)) = q11EdgeS000G003082P03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G003082P03LogY ^ 2) 2 q11EdgeS000G003082P03LogP2 q11EdgeS000G003082P03LogP3 q11EdgeS000G003082P03LogP2_exact hBridge19
theorem q11EdgeS000G003082P03LogP4_exact : (q11EdgeS000G003082P03LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G003082P03LogP4 := by
  have hBridge1 : q11EdgeS000G003082P03LogP4 = N3.frac (7106535884414897980146563792314461223330480746553311226441844329216456540477852813523796001) (228506617051983894616950222332362995843687134732885478676166436723238446277769263795769870625390625) := rfl
  have hBridge2 : q11EdgeS000G003082P03LogP3 = N3.frac (137639620023286474544529859477407122301914829407076228290342028184249) (58772489303123301449250645176782061304966335009432689862169784912368765625) := rfl
  have hBridge3 : q11EdgeS000G003082P03LogY = N3.frac (-227225592307) (1971797663245) := rfl
  have hInt4 : (1971797663245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1971797663245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3887986024778442423930025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-227225592307 : Int) * (-227225592307 : Int) * (3887986024778442423930025 : Int) = (51631469799266977582249 : Int) * 1971797663245 * 1971797663245 := rfl
  have hBridge8 : (q11EdgeS000G003082P03LogY * q11EdgeS000G003082P03LogY) = N3.frac (51631469799266977582249) (3887986024778442423930025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G003082P03LogY ^ 2) = (q11EdgeS000G003082P03LogY * q11EdgeS000G003082P03LogY) := pow_two q11EdgeS000G003082P03LogY
  have hBridge10 : (q11EdgeS000G003082P03LogY ^ 2) = N3.frac (51631469799266977582249) (3887986024778442423930025) := hBridge9.trans hBridge8
  have hInt11 : (58772489303123301449250645176782061304966335009432689862169784912368765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3887986024778442423930025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (228506617051983894616950222332362995843687134732885478676166436723238446277769263795769870625390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (137639620023286474544529859477407122301914829407076228290342028184249 : Int) * (51631469799266977582249 : Int) * (228506617051983894616950222332362995843687134732885478676166436723238446277769263795769870625390625 : Int) = (7106535884414897980146563792314461223330480746553311226441844329216456540477852813523796001 : Int) * 58772489303123301449250645176782061304966335009432689862169784912368765625 * 3887986024778442423930025 := rfl
  have hBridge15 : (q11EdgeS000G003082P03LogP3 * (q11EdgeS000G003082P03LogY ^ 2)) = N3.frac (7106535884414897980146563792314461223330480746553311226441844329216456540477852813523796001) (228506617051983894616950222332362995843687134732885478676166436723238446277769263795769870625390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (228506617051983894616950222332362995843687134732885478676166436723238446277769263795769870625390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (228506617051983894616950222332362995843687134732885478676166436723238446277769263795769870625390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7106535884414897980146563792314461223330480746553311226441844329216456540477852813523796001 : Int) * 228506617051983894616950222332362995843687134732885478676166436723238446277769263795769870625390625 = (7106535884414897980146563792314461223330480746553311226441844329216456540477852813523796001 : Int) * 228506617051983894616950222332362995843687134732885478676166436723238446277769263795769870625390625 := rfl
  have hBridge19 : (q11EdgeS000G003082P03LogP3 * (q11EdgeS000G003082P03LogY ^ 2)) = q11EdgeS000G003082P03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G003082P03LogY ^ 2) 3 q11EdgeS000G003082P03LogP3 q11EdgeS000G003082P03LogP4 q11EdgeS000G003082P03LogP3_exact hBridge19
theorem q11EdgeS000G003082P03LogP5_exact : (q11EdgeS000G003082P03LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G003082P03LogP5 := by
  have hBridge1 : q11EdgeS000G003082P03LogP5 = N3.frac (366920892893574845616190258419246536167281670287142096512701383285019561761496919329580811940753939105375674786249) (888430533667512708605787624338286720268948160794818351910405085159973085807357326375474320055394524342311477374863291015625) := rfl
  have hBridge2 : q11EdgeS000G003082P03LogP4 = N3.frac (7106535884414897980146563792314461223330480746553311226441844329216456540477852813523796001) (228506617051983894616950222332362995843687134732885478676166436723238446277769263795769870625390625) := rfl
  have hBridge3 : q11EdgeS000G003082P03LogY = N3.frac (-227225592307) (1971797663245) := rfl
  have hInt4 : (1971797663245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1971797663245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3887986024778442423930025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-227225592307 : Int) * (-227225592307 : Int) * (3887986024778442423930025 : Int) = (51631469799266977582249 : Int) * 1971797663245 * 1971797663245 := rfl
  have hBridge8 : (q11EdgeS000G003082P03LogY * q11EdgeS000G003082P03LogY) = N3.frac (51631469799266977582249) (3887986024778442423930025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G003082P03LogY ^ 2) = (q11EdgeS000G003082P03LogY * q11EdgeS000G003082P03LogY) := pow_two q11EdgeS000G003082P03LogY
  have hBridge10 : (q11EdgeS000G003082P03LogY ^ 2) = N3.frac (51631469799266977582249) (3887986024778442423930025) := hBridge9.trans hBridge8
  have hInt11 : (228506617051983894616950222332362995843687134732885478676166436723238446277769263795769870625390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3887986024778442423930025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (888430533667512708605787624338286720268948160794818351910405085159973085807357326375474320055394524342311477374863291015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7106535884414897980146563792314461223330480746553311226441844329216456540477852813523796001 : Int) * (51631469799266977582249 : Int) * (888430533667512708605787624338286720268948160794818351910405085159973085807357326375474320055394524342311477374863291015625 : Int) = (366920892893574845616190258419246536167281670287142096512701383285019561761496919329580811940753939105375674786249 : Int) * 228506617051983894616950222332362995843687134732885478676166436723238446277769263795769870625390625 * 3887986024778442423930025 := rfl
  have hBridge15 : (q11EdgeS000G003082P03LogP4 * (q11EdgeS000G003082P03LogY ^ 2)) = N3.frac (366920892893574845616190258419246536167281670287142096512701383285019561761496919329580811940753939105375674786249) (888430533667512708605787624338286720268948160794818351910405085159973085807357326375474320055394524342311477374863291015625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (888430533667512708605787624338286720268948160794818351910405085159973085807357326375474320055394524342311477374863291015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (888430533667512708605787624338286720268948160794818351910405085159973085807357326375474320055394524342311477374863291015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (366920892893574845616190258419246536167281670287142096512701383285019561761496919329580811940753939105375674786249 : Int) * 888430533667512708605787624338286720268948160794818351910405085159973085807357326375474320055394524342311477374863291015625 = (366920892893574845616190258419246536167281670287142096512701383285019561761496919329580811940753939105375674786249 : Int) * 888430533667512708605787624338286720268948160794818351910405085159973085807357326375474320055394524342311477374863291015625 := rfl
  have hBridge19 : (q11EdgeS000G003082P03LogP4 * (q11EdgeS000G003082P03LogY ^ 2)) = q11EdgeS000G003082P03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G003082P03LogY ^ 2) 4 q11EdgeS000G003082P03LogP4 q11EdgeS000G003082P03LogP5 q11EdgeS000G003082P03LogP4_exact hBridge19
theorem q11EdgeS000G003082P03LogP6_exact : (q11EdgeS000G003082P03LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G003082P03LogP6 := by
  have hBridge1 : q11EdgeS000G003082P03LogP6 = N3.frac (18944665000154683015439785770960466924259521728191061609468920269504880941842095815256544998150608863368094067368037195687240667891694001) (3454205498885742892023271085283931793444875291870856808815009188229708512974083322178420850244790351389584128147740404749251256922514488086181640625) := rfl
  have hBridge2 : q11EdgeS000G003082P03LogP5 = N3.frac (366920892893574845616190258419246536167281670287142096512701383285019561761496919329580811940753939105375674786249) (888430533667512708605787624338286720268948160794818351910405085159973085807357326375474320055394524342311477374863291015625) := rfl
  have hBridge3 : q11EdgeS000G003082P03LogY = N3.frac (-227225592307) (1971797663245) := rfl
  have hInt4 : (1971797663245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1971797663245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3887986024778442423930025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-227225592307 : Int) * (-227225592307 : Int) * (3887986024778442423930025 : Int) = (51631469799266977582249 : Int) * 1971797663245 * 1971797663245 := rfl
  have hBridge8 : (q11EdgeS000G003082P03LogY * q11EdgeS000G003082P03LogY) = N3.frac (51631469799266977582249) (3887986024778442423930025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G003082P03LogY ^ 2) = (q11EdgeS000G003082P03LogY * q11EdgeS000G003082P03LogY) := pow_two q11EdgeS000G003082P03LogY
  have hBridge10 : (q11EdgeS000G003082P03LogY ^ 2) = N3.frac (51631469799266977582249) (3887986024778442423930025) := hBridge9.trans hBridge8
  have hInt11 : (888430533667512708605787624338286720268948160794818351910405085159973085807357326375474320055394524342311477374863291015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3887986024778442423930025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3454205498885742892023271085283931793444875291870856808815009188229708512974083322178420850244790351389584128147740404749251256922514488086181640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (366920892893574845616190258419246536167281670287142096512701383285019561761496919329580811940753939105375674786249 : Int) * (51631469799266977582249 : Int) * (3454205498885742892023271085283931793444875291870856808815009188229708512974083322178420850244790351389584128147740404749251256922514488086181640625 : Int) = (18944665000154683015439785770960466924259521728191061609468920269504880941842095815256544998150608863368094067368037195687240667891694001 : Int) * 888430533667512708605787624338286720268948160794818351910405085159973085807357326375474320055394524342311477374863291015625 * 3887986024778442423930025 := rfl
  have hBridge15 : (q11EdgeS000G003082P03LogP5 * (q11EdgeS000G003082P03LogY ^ 2)) = N3.frac (18944665000154683015439785770960466924259521728191061609468920269504880941842095815256544998150608863368094067368037195687240667891694001) (3454205498885742892023271085283931793444875291870856808815009188229708512974083322178420850244790351389584128147740404749251256922514488086181640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3454205498885742892023271085283931793444875291870856808815009188229708512974083322178420850244790351389584128147740404749251256922514488086181640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3454205498885742892023271085283931793444875291870856808815009188229708512974083322178420850244790351389584128147740404749251256922514488086181640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (18944665000154683015439785770960466924259521728191061609468920269504880941842095815256544998150608863368094067368037195687240667891694001 : Int) * 3454205498885742892023271085283931793444875291870856808815009188229708512974083322178420850244790351389584128147740404749251256922514488086181640625 = (18944665000154683015439785770960466924259521728191061609468920269504880941842095815256544998150608863368094067368037195687240667891694001 : Int) * 3454205498885742892023271085283931793444875291870856808815009188229708512974083322178420850244790351389584128147740404749251256922514488086181640625 := rfl
  have hBridge19 : (q11EdgeS000G003082P03LogP5 * (q11EdgeS000G003082P03LogY ^ 2)) = q11EdgeS000G003082P03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G003082P03LogY ^ 2) 5 q11EdgeS000G003082P03LogP5 q11EdgeS000G003082P03LogP6 q11EdgeS000G003082P03LogP5_exact hBridge19
def q11EdgeS000G003082P03LogPositive : QI := ⟨((634852718693 : Rat) / 549755813888), ((1269705437391 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G003082P03LogPositive_exact : logPos q11EdgeS000G003082P03LogArgument q11EdgeS000G003082P03LogK = q11EdgeS000G003082P03LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G003082P03LogArgument q11EdgeS000G003082P03LogK q11EdgeS000G003082P03LogDown q11EdgeS000G003082P03LogUp q11EdgeS000G003082P03LogY q11EdgeS000G003082P03LogH0 q11EdgeS000G003082P03LogP6 q11EdgeS000G003082P03LogPositive
    q11EdgeS000G003082P03LogDown_exact q11EdgeS000G003082P03LogUp_exact q11EdgeS000G003082P03LogY_exact q11EdgeS000G003082P03LogH0_exact q11EdgeS000G003082P03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G003082P03LogDown = N3.frac (872286035469) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G003082P03LogUp = N3.frac (436143017735) (549755813888) := rfl
  have hBridge6 : q11EdgeS000G003082P03LogY = N3.frac (-227225592307) (1971797663245) := rfl
  have hBridge7 : q11EdgeS000G003082P03LogH0 = N3.frac (88347093127636650585321864727202051564512991210645913318403491247105570212724714280725216076916113191998930217384710994136516) (87954622833083758151972974809490385306625867918687016839130103430837335494928375311171957685484057909888836260111465810546875) := rfl
  have hBridge8 : q11EdgeS000G003082P03LogP6 = N3.frac (18944665000154683015439785770960466924259521728191061609468920269504880941842095815256544998150608863368094067368037195687240667891694001) (3454205498885742892023271085283931793444875291870856808815009188229708512974083322178420850244790351389584128147740404749251256922514488086181640625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (872286035469 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 872286035468 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G003082P03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1971797663245 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1971797663244 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-227225592307 : Int) * 1 < (0 : Int) * 1971797663245 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 227225592306 rfl
  have hBridge16 : q11EdgeS000G003082P03LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G003082P03LogY) = N3.frac (227225592307) (1971797663245) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-227225592307) (1971797663245))
  have hInt18 : (1971797663245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (87954622833083758151972974809490385306625867918687016839130103430837335494928375311171957685484057909888836260111465810546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (173428719773869876001423031315744390796899569177537071471916704023460215602601865987213215906609484043419066115400213288468038000537109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-227225592307 : Int) * (88347093127636650585321864727202051564512991210645913318403491247105570212724714280725216076916113191998930217384710994136516 : Int) * (173428719773869876001423031315744390796899569177537071471916704023460215602601865987213215906609484043419066115400213288468038000537109375 : Int) = (-20074720564528927080331358952876217141612020449835302657823213182240253290945349190775128696587822690004213331955601224128684652117382412 : Int) * 1971797663245 * 87954622833083758151972974809490385306625867918687016839130103430837335494928375311171957685484057909888836260111465810546875 := rfl
  have hBridge22 : (q11EdgeS000G003082P03LogY * q11EdgeS000G003082P03LogH0) = N3.frac (-20074720564528927080331358952876217141612020449835302657823213182240253290945349190775128696587822690004213331955601224128684652117382412) (173428719773869876001423031315744390796899569177537071471916704023460215602601865987213215906609484043419066115400213288468038000537109375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (173428719773869876001423031315744390796899569177537071471916704023460215602601865987213215906609484043419066115400213288468038000537109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (173428719773869876001423031315744390796899569177537071471916704023460215602601865987213215906609484043419066115400213288468038000537109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-20074720564528927080331358952876217141612020449835302657823213182240253290945349190775128696587822690004213331955601224128684652117382412 : Int) * (173428719773869876001423031315744390796899569177537071471916704023460215602601865987213215906609484043419066115400213288468038000537109375 : Int) = (-40149441129057854160662717905752434283224040899670605315646426364480506581890698381550257393175645380008426663911202448257369304234764824 : Int) * 1 * 173428719773869876001423031315744390796899569177537071471916704023460215602601865987213215906609484043419066115400213288468038000537109375 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G003082P03LogY * q11EdgeS000G003082P03LogH0)) = N3.frac (-40149441129057854160662717905752434283224040899670605315646426364480506581890698381550257393175645380008426663911202448257369304234764824) (173428719773869876001423031315744390796899569177537071471916704023460215602601865987213215906609484043419066115400213288468038000537109375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1971797663245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (3454205498885742892023271085283931793444875291870856808815009188229708512974083322178420850244790351389584128147740404749251256922514488086181640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6810994331070937285737354276124031817660567109231392799937432834834543604169781259917336715476863701104904422514055160211444128563193197637990351158995361328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (227225592307 : Int) * (18944665000154683015439785770960466924259521728191061609468920269504880941842095815256544998150608863368094067368037195687240667891694001 : Int) * (6810994331070937285737354276124031817660567109231392799937432834834543604169781259917336715476863701104904422514055160211444128563193197637990351158995361328125 : Int) = (4304712725717840094803138147899682737146152332072750233874704127946004641637586241287914484363170318571499209423395012350040526684148446302823650307 : Int) * 1971797663245 * 3454205498885742892023271085283931793444875291870856808815009188229708512974083322178420850244790351389584128147740404749251256922514488086181640625 := rfl
  have hBridge32 : ((-q11EdgeS000G003082P03LogY) * q11EdgeS000G003082P03LogP6) = N3.frac (4304712725717840094803138147899682737146152332072750233874704127946004641637586241287914484363170318571499209423395012350040526684148446302823650307) (6810994331070937285737354276124031817660567109231392799937432834834543604169781259917336715476863701104904422514055160211444128563193197637990351158995361328125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1971797663245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1971797663245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3887986024778442423930025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-227225592307 : Int) * (-227225592307 : Int) * (3887986024778442423930025 : Int) = (51631469799266977582249 : Int) * 1971797663245 * 1971797663245 := rfl
  have hBridge37 : (q11EdgeS000G003082P03LogY * q11EdgeS000G003082P03LogY) = N3.frac (51631469799266977582249) (3887986024778442423930025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G003082P03LogY ^ 2) = (q11EdgeS000G003082P03LogY * q11EdgeS000G003082P03LogY) := pow_two q11EdgeS000G003082P03LogY
  have hBridge39 : (q11EdgeS000G003082P03LogY ^ 2) = N3.frac (51631469799266977582249) (3887986024778442423930025) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3887986024778442423930025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3887986024778442423930025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3887986024778442423930025 - (51631469799266977582249 : Int) * 1) * (3887986024778442423930025 : Int) = (3836354554979175446347776 : Int) * 1 * 3887986024778442423930025 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G003082P03LogY ^ 2)) = N3.frac (3836354554979175446347776) (3887986024778442423930025) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (6810994331070937285737354276124031817660567109231392799937432834834543604169781259917336715476863701104904422514055160211444128563193197637990351158995361328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3887986024778442423930025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (6720546051198916091874514728246222917708870991053526575409256467670775441112146238013534014567461922601805730135600657908285593125109457972812893388800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3836354554979175446347776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (4304712725717840094803138147899682737146152332072750233874704127946004641637586241287914484363170318571499209423395012350040526684148446302823650307 : Int) * 3887986024778442423930025 * (6720546051198916091874514728246222917708870991053526575409256467670775441112146238013534014567461922601805730135600657908285593125109457972812893388800000000000 : Int) = (4304712725717840094803138147899682737146152332072750233874704127946004641637586241287914484363170318571499209423395012350040526684148446302823650307 : Int) * 6810994331070937285737354276124031817660567109231392799937432834834543604169781259917336715476863701104904422514055160211444128563193197637990351158995361328125 * (3836354554979175446347776 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G003082P03LogY) * q11EdgeS000G003082P03LogP6) / ((1 : Rat) - (q11EdgeS000G003082P03LogY ^ 2))) = N3.frac (4304712725717840094803138147899682737146152332072750233874704127946004641637586241287914484363170318571499209423395012350040526684148446302823650307) (6720546051198916091874514728246222917708870991053526575409256467670775441112146238013534014567461922601805730135600657908285593125109457972812893388800000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (6720546051198916091874514728246222917708870991053526575409256467670775441112146238013534014567461922601805730135600657908285593125109457972812893388800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (3360273025599458045937257364123111458854435495526763287704628233835387720556073119006767007283730961300902865067800328954142796562554728986406446694400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (4304712725717840094803138147899682737146152332072750233874704127946004641637586241287914484363170318571499209423395012350040526684148446302823650307 : Int) * (3360273025599458045937257364123111458854435495526763287704628233835387720556073119006767007283730961300902865067800328954142796562554728986406446694400000000000 : Int) = (4304712725717840094803138147899682737146152332072750233874704127946004641637586241287914484363170318571499209423395012350040526684148446302823650307 : Int) * 1 * 6720546051198916091874514728246222917708870991053526575409256467670775441112146238013534014567461922601805730135600657908285593125109457972812893388800000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G003082P03LogY) * q11EdgeS000G003082P03LogP6) / ((1 : Rat) - (q11EdgeS000G003082P03LogY ^ 2)))) = N3.frac (4304712725717840094803138147899682737146152332072750233874704127946004641637586241287914484363170318571499209423395012350040526684148446302823650307) (3360273025599458045937257364123111458854435495526763287704628233835387720556073119006767007283730961300902865067800328954142796562554728986406446694400000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS000G003082P03LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS000G003082P03LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS000G003082P03LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G003082P03LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((436143017735 : Int) * 1099511627776 - (872286035469 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS000G003082P03LogUp - q11EdgeS000G003082P03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (872286035469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (872286035469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (872286035469 : Int) = (1 : Int) * 1099511627776 * (872286035469 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G003082P03LogUp - q11EdgeS000G003082P03LogDown) / q11EdgeS000G003082P03LogDown) = N3.frac (1) (872286035469) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (173428719773869876001423031315744390796899569177537071471916704023460215602601865987213215906609484043419066115400213288468038000537109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (3360273025599458045937257364123111458854435495526763287704628233835387720556073119006767007283730961300902865067800328954142796562554728986406446694400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (22177801968956423103185898603212535628439274270476637698850546343313558955670082585444662248072624344585958909447482171097342457312861211310282548183040000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-40149441129057854160662717905752434283224040899670605315646426364480506581890698381550257393175645380008426663911202448257369304234764824 : Int) * 3360273025599458045937257364123111458854435495526763287704628233835387720556073119006767007283730961300902865067800328954142796562554728986406446694400000000000 - (4304712725717840094803138147899682737146152332072750233874704127946004641637586241287914484363170318571499209423395012350040526684148446302823650307 : Int) * 173428719773869876001423031315744390796899569177537071471916704023460215602601865987213215906609484043419066115400213288468038000537109375) * (22177801968956423103185898603212535628439274270476637698850546343313558955670082585444662248072624344585958909447482171097342457312861211310282548183040000000000 : Int) = (-5134249711872722686552579259339693738727745849231369037183563668148985047833242458376911145799537790603595938334152323917509821998108113195360343025427338606407 : Int) * 173428719773869876001423031315744390796899569177537071471916704023460215602601865987213215906609484043419066115400213288468038000537109375 * 3360273025599458045937257364123111458854435495526763287704628233835387720556073119006767007283730961300902865067800328954142796562554728986406446694400000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G003082P03LogY * q11EdgeS000G003082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS000G003082P03LogY) * q11EdgeS000G003082P03LogP6) / ((1 : Rat) - (q11EdgeS000G003082P03LogY ^ 2))))) = N3.frac (-5134249711872722686552579259339693738727745849231369037183563668148985047833242458376911145799537790603595938334152323917509821998108113195360343025427338606407) (22177801968956423103185898603212535628439274270476637698850546343313558955670082585444662248072624344585958909447482171097342457312861211310282548183040000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G003082P03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (22177801968956423103185898603212535628439274270476637698850546343313558955670082585444662248072624344585958909447482171097342457312861211310282548183040000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (1082900486765450346835248955234987091232386438988117075139186833169607370882328251242415148831671110575486274875365340385612424673479551333509890048000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-5134249711872722686552579259339693738727745849231369037183563668148985047833242458376911145799537790603595938334152323917509821998108113195360343025427338606407 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 22177801968956423103185898603212535628439274270476637698850546343313558955670082585444662248072624344585958909447482171097342457312861211310282548183040000000000) * (1082900486765450346835248955234987091232386438988117075139186833169607370882328251242415148831671110575486274875365340385612424673479551333509890048000000000000000000000 : Int) = (1250523051744393267507824332618735981834508711903449231877454243125516480411723652711306336941502524157753141311397759115416387459796721332020260459403145699223051167157 : Int) * 22177801968956423103185898603212535628439274270476637698850546343313558955670082585444662248072624344585958909447482171097342457312861211310282548183040000000000 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G003082P03LogY * q11EdgeS000G003082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS000G003082P03LogY) * q11EdgeS000G003082P03LogP6) / ((1 : Rat) - (q11EdgeS000G003082P03LogY ^ 2))))) + ((q11EdgeS000G003082P03LogK : Rat) * L2.lo)) = N3.frac (1250523051744393267507824332618735981834508711903449231877454243125516480411723652711306336941502524157753141311397759115416387459796721332020260459403145699223051167157) (1082900486765450346835248955234987091232386438988117075139186833169607370882328251242415148831671110575486274875365340385612424673479551333509890048000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (173428719773869876001423031315744390796899569177537071471916704023460215602601865987213215906609484043419066115400213288468038000537109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3360273025599458045937257364123111458854435495526763287704628233835387720556073119006767007283730961300902865067800328954142796562554728986406446694400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (110889009844782115515929493016062678142196371352383188494252731716567794778350412927223311240363121722929794547237410855486712286564306056551412740915200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-40149441129057854160662717905752434283224040899670605315646426364480506581890698381550257393175645380008426663911202448257369304234764824 : Int) * 3360273025599458045937257364123111458854435495526763287704628233835387720556073119006767007283730961300902865067800328954142796562554728986406446694400000000000 + (4304712725717840094803138147899682737146152332072750233874704127946004641637586241287914484363170318571499209423395012350040526684148446302823650307 : Int) * 173428719773869876001423031315744390796899569177537071471916704023460215602601865987213215906609484043419066115400213288468038000537109375) * (110889009844782115515929493016062678142196371352383188494252731716567794778350412927223311240363121722929794547237410855486712286564306056551412740915200000000000 : Int) = (-25671248559079502392865518850441461575877350185505199132001016825309194766721775985536475037072686597050010450645042671765605039175437891215647917671150332111773 : Int) * 173428719773869876001423031315744390796899569177537071471916704023460215602601865987213215906609484043419066115400213288468038000537109375 * 3360273025599458045937257364123111458854435495526763287704628233835387720556073119006767007283730961300902865067800328954142796562554728986406446694400000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G003082P03LogY * q11EdgeS000G003082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS000G003082P03LogY) * q11EdgeS000G003082P03LogP6) / ((1 : Rat) - (q11EdgeS000G003082P03LogY ^ 2))))) = N3.frac (-25671248559079502392865518850441461575877350185505199132001016825309194766721775985536475037072686597050010450645042671765605039175437891215647917671150332111773) (110889009844782115515929493016062678142196371352383188494252731716567794778350412927223311240363121722929794547237410855486712286564306056551412740915200000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (110889009844782115515929493016062678142196371352383188494252731716567794778350412927223311240363121722929794547237410855486712286564306056551412740915200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (872286035469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (110889009844782115515929493016062678142196371352383188494252731716567794778350412927223311240363121722929794547237410855486712286564306056551412740915200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-25671248559079502392865518850441461575877350185505199132001016825309194766721775985536475037072686597050010450645042671765605039175437891215647917671150332111773 : Int) * 872286035469 + (1 : Int) * 110889009844782115515929493016062678142196371352383188494252731716567794778350412927223311240363121722929794547237410855486712286564306056551412740915200000000000) * (110889009844782115515929493016062678142196371352383188494252731716567794778350412927223311240363121722929794547237410855486712286564306056551412740915200000000000 : Int) = (-25671248558952377796877735233112704299041116626743705452587425556650080641714096285437013243464382722234373164379883208002233403459103839008101530010350332111773 : Int) * 110889009844782115515929493016062678142196371352383188494252731716567794778350412927223311240363121722929794547237410855486712286564306056551412740915200000000000 * 872286035469 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G003082P03LogY * q11EdgeS000G003082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS000G003082P03LogY) * q11EdgeS000G003082P03LogP6) / ((1 : Rat) - (q11EdgeS000G003082P03LogY ^ 2))))) + ((q11EdgeS000G003082P03LogUp - q11EdgeS000G003082P03LogDown) / q11EdgeS000G003082P03LogDown)) = N3.frac (-25671248558952377796877735233112704299041116626743705452587425556650080641714096285437013243464382722234373164379883208002233403459103839008101530010350332111773) (110889009844782115515929493016062678142196371352383188494252731716567794778350412927223311240363121722929794547237410855486712286564306056551412740915200000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G003082P03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (110889009844782115515929493016062678142196371352383188494252731716567794778350412927223311240363121722929794547237410855486712286564306056551412740915200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (1082900486765450346835248955234987091232386438988117075139186833169607370882328251242415148831671110575486274875365340385612424673479551333509890048000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-25671248558952377796877735233112704299041116626743705452587425556650080641714096285437013243464382722234373164379883208002233403459103839008101530010350332111773 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 110889009844782115515929493016062678142196371352383188494252731716567794778350412927223311240363121722929794547237410855486712286564306056551412740915200000000000) * (1082900486765450346835248955234987091232386438988117075139186833169607370882328251242415148831671110575486274875365340385612424673479551333509890048000000000000000000000 : Int) = (1250523051748409240516681159603846612944171520550375648768223633035668931333995346753109833768553374320234129102136085824705208706143513799595198054031221607752004541003 : Int) * 110889009844782115515929493016062678142196371352383188494252731716567794778350412927223311240363121722929794547237410855486712286564306056551412740915200000000000 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G003082P03LogY * q11EdgeS000G003082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS000G003082P03LogY) * q11EdgeS000G003082P03LogP6) / ((1 : Rat) - (q11EdgeS000G003082P03LogY ^ 2))))) + ((q11EdgeS000G003082P03LogUp - q11EdgeS000G003082P03LogDown) / q11EdgeS000G003082P03LogDown)) + ((q11EdgeS000G003082P03LogK : Rat) * L2.hi)) = N3.frac (1250523051748409240516681159603846612944171520550375648768223633035668931333995346753109833768553374320234129102136085824705208706143513799595198054031221607752004541003) (1082900486765450346835248955234987091232386438988117075139186833169607370882328251242415148831671110575486274875365340385612424673479551333509890048000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (1082900486765450346835248955234987091232386438988117075139186833169607370882328251242415148831671110575486274875365340385612424673479551333509890048000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1269705437386 : Int) * 1082900486765450346835248955234987091232386438988117075139186833169607370882328251242415148831671110575486274875365340385612424673479551333509890048000000000000000000000 ≤ (1250523051744393267507824332618735981834508711903449231877454243125516480411723652711306336941502524157753141311397759115416387459796721332020260459403145699223051167157 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 850480817308167185048433099161131190232298144380338575906143690172579084713721867626107285355749003806729275931420460430274869396245026377233758639630687302129740152832 rfl
  have hInt115 : (1250523051744393267507824332618735981834508711903449231877454243125516480411723652711306336941502524157753141311397759115416387459796721332020260459403145699223051167157 : Int) * 1099511627776 < ((1269705437386 : Int)+1) * 1082900486765450346835248955234987091232386438988117075139186833169607370882328251242415148831671110575486274875365340385612424673479551333509890048000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 232419669457283161786815856073855901000088294607778499233043142997028286168606383616307863475922106768756998943944879955337555277234524956276131408369312697870259847167 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G003082P03LogY * q11EdgeS000G003082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS000G003082P03LogY) * q11EdgeS000G003082P03LogP6) / ((1 : Rat) - (q11EdgeS000G003082P03LogY ^ 2))))) + ((q11EdgeS000G003082P03LogK : Rat) * L2.lo))) = N3.frac (1269705437386) 1099511627776 := root129_rdn_cert (1269705437386 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (1082900486765450346835248955234987091232386438988117075139186833169607370882328251242415148831671110575486274875365340385612424673479551333509890048000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1269705437391 : Int)-1) * 1082900486765450346835248955234987091232386438988117075139186833169607370882328251242415148831671110575486274875365340385612424673479551333509890048000000000000000000000 < (1250523051748409240516681159603846612944171520550375648768223633035668931333995346753109833768553374320234129102136085824705208706143513799595198054031221607752004541003 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 934487890319016101036829805049202723172825083292902964495548059357052368816812249695978101703209529951863833430608486778880050122102154974327973945190293005152265699327 rfl
  have hInt119 : (1250523051748409240516681159603846612944171520550375648768223633035668931333995346753109833768553374320234129102136085824705208706143513799595198054031221607752004541003 : Int) * 1099511627776 ≤ (1269705437391 : Int) * 1082900486765450346835248955234987091232386438988117075139186833169607370882328251242415148831671110575486274875365340385612424673479551333509890048000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 148412596446434245798419150185784368059561355695214110643638773812555002065516001546437047128461580623622441444756853606732374551377396359181916102809706994847734300672 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G003082P03LogY * q11EdgeS000G003082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS000G003082P03LogY) * q11EdgeS000G003082P03LogP6) / ((1 : Rat) - (q11EdgeS000G003082P03LogY ^ 2))))) + ((q11EdgeS000G003082P03LogUp - q11EdgeS000G003082P03LogDown) / q11EdgeS000G003082P03LogDown)) + ((q11EdgeS000G003082P03LogK : Rat) * L2.hi))) = N3.frac (1269705437391) 1099511627776 := root129_rup_cert (1269705437391 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G003082P03LogPositive.lo = N3.frac (634852718693) (549755813888) := rfl
  have hBridge122 : q11EdgeS000G003082P03LogPositive.hi = N3.frac (1269705437391) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1269705437386 : Int) * 549755813888 = (634852718693 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G003082P03LogY * q11EdgeS000G003082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS000G003082P03LogY) * q11EdgeS000G003082P03LogP6) / ((1 : Rat) - (q11EdgeS000G003082P03LogY ^ 2))))) + ((q11EdgeS000G003082P03LogK : Rat) * L2.lo))) = q11EdgeS000G003082P03LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1269705437391 : Int) * 1099511627776 = (1269705437391 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G003082P03LogY * q11EdgeS000G003082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS000G003082P03LogY) * q11EdgeS000G003082P03LogP6) / ((1 : Rat) - (q11EdgeS000G003082P03LogY ^ 2))))) + ((q11EdgeS000G003082P03LogUp - q11EdgeS000G003082P03LogDown) / q11EdgeS000G003082P03LogDown)) + ((q11EdgeS000G003082P03LogK : Rat) * L2.hi))) = q11EdgeS000G003082P03LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G003082P03LogValue : QI := ⟨((634852718693 : Rat) / 549755813888), ((1269705437391 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G003082P03LogValue_exact : logI q11EdgeS000G003082P03LogArgument = q11EdgeS000G003082P03LogValue := by
  refine q11LogI082_exact q11EdgeS000G003082P03LogArgument q11EdgeS000G003082P03LogK q11EdgeS000G003082P03LogPositive q11EdgeS000G003082P03LogValue q11EdgeS000G003082P03LogK_exact q11EdgeS000G003082P03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G003082P03LogArgument = N3.frac (4958443512298860270608243642652669595978801) (1562522520066418111004691776090589751562500) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1562522520066418111004691776090589751562500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1562522520066418111004691776090589751562499 rfl
  have hInt7 : (0 : Int) * 1562522520066418111004691776090589751562500 < (4958443512298860270608243642652669595978801 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4958443512298860270608243642652669595978800 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G003082P03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G003082P03LogPositive.lo = N3.frac (634852718693) (549755813888) := rfl
  have hBridge10 : q11EdgeS000G003082P03LogPositive.hi = N3.frac (1269705437391) (1099511627776) := rfl
  have hBridge11 : q11EdgeS000G003082P03LogValue.lo = N3.frac (634852718693) (549755813888) := rfl
  have hBridge12 : q11EdgeS000G003082P03LogValue.hi = N3.frac (1269705437391) (1099511627776) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (634852718693 : Int) * 549755813888 = (634852718693 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS000G003082P03LogPositive.lo = q11EdgeS000G003082P03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1269705437391 : Int) * 1099511627776 = (1269705437391 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS000G003082P03LogPositive.hi = q11EdgeS000G003082P03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G003082P03AtanMagnitude : Rat := ((2226743017002966190599 : Rat) / 7684303962500000000)
def q11EdgeS000G003082P03AtanReduced : Rat := ((7684303962500000000 : Rat) / 2226743017002966190599)
def q11EdgeS000G003082P03AtanRatio : Rat := ((7684303962500000000 : Rat) / 2226743017002966190599)
def q11EdgeS000G003082P03AtanDown : Rat := ((3794322691 : Rat) / 1099511627776)
def q11EdgeS000G003082P03AtanUp : Rat := ((948580673 : Rat) / 274877906944)
def q11EdgeS000G003082P03AtanIndex : Nat := 0
theorem q11EdgeS000G003082P03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G003082P03AtanArgument = q11EdgeS000G003082P03AtanMagnitude := by
  have hBridge1 : q11EdgeS000G003082P03AtanArgument = N3.frac (2226743017002966190599) (7684303962500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (7684303962500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7684303962499999999 rfl
  have hInt5 : (0 : Int) * 7684303962500000000 ≤ (2226743017002966190599 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2226743017002966190599 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G003082P03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G003082P03AtanMagnitude = N3.frac (2226743017002966190599) (7684303962500000000) := rfl
  have hInt8 : (7684303962500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (7684303962500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2226743017002966190599 : Int) * 7684303962500000000 = (2226743017002966190599 : Int) * 7684303962500000000 := rfl
  have hBridge11 : q11EdgeS000G003082P03AtanArgument = q11EdgeS000G003082P03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G003082P03AtanReduced_exact : q11AtanPArg082 q11EdgeS000G003082P03AtanMagnitude = q11EdgeS000G003082P03AtanReduced := by
  have hBridge1 : q11EdgeS000G003082P03AtanMagnitude = N3.frac (2226743017002966190599) (7684303962500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (7684303962500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7684303962499999999 rfl
  have hInt5 : (1 : Int) * 7684303962500000000 < (2226743017002966190599 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2219058713040466190598 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G003082P03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (7684303962500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2226743017002966190599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2226743017002966190599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 7684303962500000000 * (2226743017002966190599 : Int) = (7684303962500000000 : Int) * 1 * (2226743017002966190599 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G003082P03AtanMagnitude) = N3.frac (7684303962500000000) (2226743017002966190599) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G003082P03AtanReduced = N3.frac (7684303962500000000) (2226743017002966190599) := rfl
  have hInt14 : (2226743017002966190599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2226743017002966190599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7684303962500000000 : Int) * 2226743017002966190599 = (7684303962500000000 : Int) * 2226743017002966190599 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G003082P03AtanMagnitude) = q11EdgeS000G003082P03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G003082P03AtanIndex_exact : atIdx q11EdgeS000G003082P03AtanReduced = q11EdgeS000G003082P03AtanIndex := by
  have hBridge1 : q11EdgeS000G003082P03AtanReduced = N3.frac (7684303962500000000) (2226743017002966190599) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (2226743017002966190599 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2226743017002966190598 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (7684303962500000000 : Int) * 8 < (1 : Int) * 2226743017002966190599 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2165268585302966190598 rfl
  have hBridge13 : q11EdgeS000G003082P03AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G003082P03AtanIndex]
theorem q11EdgeS000G003082P03AtanRatio_exact : (q11EdgeS000G003082P03AtanReduced - (q11EdgeS000G003082P03AtanIndex : Rat) / 4) / (1 + q11EdgeS000G003082P03AtanReduced * ((q11EdgeS000G003082P03AtanIndex : Rat) / 4)) = q11EdgeS000G003082P03AtanRatio := by
  have hBridge1 : q11EdgeS000G003082P03AtanReduced = N3.frac (7684303962500000000) (2226743017002966190599) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G003082P03AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G003082P03AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G003082P03AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G003082P03AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (2226743017002966190599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2226743017002966190599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((7684303962500000000 : Int) * 1 - (0 : Int) * 2226743017002966190599) * (2226743017002966190599 : Int) = (7684303962500000000 : Int) * 2226743017002966190599 * 1 := rfl
  have hBridge16 : (q11EdgeS000G003082P03AtanReduced - ((q11EdgeS000G003082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (7684303962500000000) (2226743017002966190599) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (2226743017002966190599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (7684303962500000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 2226743017002966190599 * 1 := rfl
  have hBridge22 : (q11EdgeS000G003082P03AtanReduced * ((q11EdgeS000G003082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G003082P03AtanReduced * ((q11EdgeS000G003082P03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2226743017002966190599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2226743017002966190599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (7684303962500000000 : Int) * 1 * (2226743017002966190599 : Int) = (7684303962500000000 : Int) * 2226743017002966190599 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G003082P03AtanReduced - ((q11EdgeS000G003082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G003082P03AtanReduced * ((q11EdgeS000G003082P03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (7684303962500000000) (2226743017002966190599) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G003082P03AtanRatio = N3.frac (7684303962500000000) (2226743017002966190599) := rfl
  have hInt35 : (2226743017002966190599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (2226743017002966190599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (7684303962500000000 : Int) * 2226743017002966190599 = (7684303962500000000 : Int) * 2226743017002966190599 := rfl
  have hBridge38 : ((q11EdgeS000G003082P03AtanReduced - ((q11EdgeS000G003082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G003082P03AtanReduced * ((q11EdgeS000G003082P03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G003082P03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G003082P03AtanDown_exact : rdn q11EdgeS000G003082P03AtanRatio = q11EdgeS000G003082P03AtanDown := by
  have hBridge1 : q11EdgeS000G003082P03AtanRatio = N3.frac (7684303962500000000) (2226743017002966190599) := rfl
  have hInt2 : 0 < (2226743017002966190599 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (3794322691 : Int) * 2226743017002966190599 ≤ (7684303962500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1693788431104383418091 rfl
  have hInt4 : (7684303962500000000 : Int) * 1099511627776 < ((3794322691 : Int)+1) * 2226743017002966190599 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 532954585898582772507 rfl
  have hBridge5 : (rdn q11EdgeS000G003082P03AtanRatio) = N3.frac (3794322691) 1099511627776 := root129_rdn_cert (3794322691 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G003082P03AtanDown = N3.frac (3794322691) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3794322691 : Int) * 1099511627776 = (3794322691 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G003082P03AtanRatio) = q11EdgeS000G003082P03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G003082P03AtanUp_exact : rup q11EdgeS000G003082P03AtanRatio = q11EdgeS000G003082P03AtanUp := by
  have hBridge1 : q11EdgeS000G003082P03AtanRatio = N3.frac (7684303962500000000) (2226743017002966190599) := rfl
  have hInt2 : 0 < (2226743017002966190599 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((3794322692 : Int)-1) * 2226743017002966190599 < (7684303962500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1693788431104383418090 rfl
  have hInt4 : (7684303962500000000 : Int) * 1099511627776 ≤ (3794322692 : Int) * 2226743017002966190599 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 532954585898582772508 rfl
  have hBridge5 : (rup q11EdgeS000G003082P03AtanRatio) = N3.frac (3794322692) 1099511627776 := root129_rup_cert (3794322692 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G003082P03AtanUp = N3.frac (948580673) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3794322692 : Int) * 274877906944 = (948580673 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G003082P03AtanRatio) = q11EdgeS000G003082P03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G003082P03AtanH0 : Rat := ((8947460309774230132041533315791610379671726922039011003614923246396522046510604292323082674582534546554778151601114524933133 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS000G003082P03AtanH1 : Rat := ((2467047398732840755151609359380460647228960587907516483879556668639341123590168262575233568291877147 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS000G003082P03AtanH2 : Rat := ((1224414600657974578281017900341711517889388102181856017250290954553467658493 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS000G003082P03AtanH3 : Rat := ((144687321941864998792425468969698373592278595663855 : Rat) / (693 * 2 ^ 160))
def q11EdgeS000G003082P03AtanH4 : Rat := ((13298054443798769984434607 : Rat) / (99 * 2 ^ 80))
def q11EdgeS000G003082P03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G003082P03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G003082P03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G003082P03AtanP1 : Rat := ((14396884683437481481 : Rat) / (1 * 2 ^ 80))
def q11EdgeS000G003082P03AtanP2 : Rat := ((207270288588196751355001501092217953361 : Rat) / (1 * 2 ^ 160))
def q11EdgeS000G003082P03AtanP3 : Rat := ((2984046443107076416992042320418735236695635897374159207641 : Rat) / (1 * 2 ^ 240))
def q11EdgeS000G003082P03AtanP4 : Rat := ((42960972531434364454006521048210119714967244815347484955110140644091571196321 : Rat) / (1 * 2 ^ 320))
def q11EdgeS000G003082P03AtanP5 : Rat := ((618504167423385767515978365676725906301836888300878537601105915664684498652813265317826452831401 : Rat) / (1 * 2 ^ 400))
def q11EdgeS000G003082P03AtanP6 : Rat := ((8904533174619994251520042650177840036606422288663294948347101237324432025905068708181806037748307690616540952784881 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS000G003082P03AtanH6_exact : hsum (-q11EdgeS000G003082P03AtanDown ^ 2) 6 0 = q11EdgeS000G003082P03AtanH6 := by
  have hBridge1 : q11EdgeS000G003082P03AtanDown = N3.frac (3794322691) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3794322691 : Int) * (3794322691 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14396884683437481481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G003082P03AtanDown * q11EdgeS000G003082P03AtanDown) = N3.frac (14396884683437481481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G003082P03AtanDown ^ 2) = (q11EdgeS000G003082P03AtanDown * q11EdgeS000G003082P03AtanDown) := pow_two q11EdgeS000G003082P03AtanDown
  have hBridge8 : (q11EdgeS000G003082P03AtanDown ^ 2) = N3.frac (14396884683437481481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G003082P03AtanDown ^ 2)) = N3.frac (-14396884683437481481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14396884683437481481) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G003082P03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G003082P03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G003082P03AtanH5_exact : hsum (-q11EdgeS000G003082P03AtanDown ^ 2) 5 1 = q11EdgeS000G003082P03AtanH5 := by
  have hBridge1 : q11EdgeS000G003082P03AtanDown = N3.frac (3794322691) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3794322691 : Int) * (3794322691 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14396884683437481481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G003082P03AtanDown * q11EdgeS000G003082P03AtanDown) = N3.frac (14396884683437481481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G003082P03AtanDown ^ 2) = (q11EdgeS000G003082P03AtanDown * q11EdgeS000G003082P03AtanDown) := pow_two q11EdgeS000G003082P03AtanDown
  have hBridge8 : (q11EdgeS000G003082P03AtanDown ^ 2) = N3.frac (14396884683437481481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G003082P03AtanDown ^ 2)) = N3.frac (-14396884683437481481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14396884683437481481) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G003082P03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G003082P03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-14396884683437481481 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G003082P03AtanDown ^ 2)) * q11EdgeS000G003082P03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G003082P03AtanDown ^ 2)) * q11EdgeS000G003082P03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G003082P03AtanDown ^ 2)) * q11EdgeS000G003082P03AtanH6)) = q11EdgeS000G003082P03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G003082P03AtanDown ^ 2) 5 0 q11EdgeS000G003082P03AtanH6 q11EdgeS000G003082P03AtanH5 q11EdgeS000G003082P03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_485937b5036e8170 : q11EdgeS000G003082P03AtanH4 = N3.frac (13298054443798769984434607) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G003082P03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G003082P03AtanH4_exact : hsum (-q11EdgeS000G003082P03AtanDown ^ 2) 4 2 = q11EdgeS000G003082P03AtanH4 := by
  have hBridge1 : q11EdgeS000G003082P03AtanDown = N3.frac (3794322691) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3794322691 : Int) * (3794322691 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14396884683437481481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G003082P03AtanDown * q11EdgeS000G003082P03AtanDown) = N3.frac (14396884683437481481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G003082P03AtanDown ^ 2) = (q11EdgeS000G003082P03AtanDown * q11EdgeS000G003082P03AtanDown) := pow_two q11EdgeS000G003082P03AtanDown
  have hBridge8 : (q11EdgeS000G003082P03AtanDown ^ 2) = N3.frac (14396884683437481481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G003082P03AtanDown ^ 2)) = N3.frac (-14396884683437481481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14396884683437481481) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G003082P03AtanH4 = N3.frac (13298054443798769984434607) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_485937b5036e8170
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G003082P03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-14396884683437481481 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-14396884683437481481 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G003082P03AtanDown ^ 2)) * q11EdgeS000G003082P03AtanH5) = N3.frac (-14396884683437481481) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-14396884683437481481 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13298054443798769984434607 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G003082P03AtanDown ^ 2)) * q11EdgeS000G003082P03AtanH5)) = N3.frac (13298054443798769984434607) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13298054443798769984434607 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13298054443798769984434607 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G003082P03AtanDown ^ 2)) * q11EdgeS000G003082P03AtanH5)) = q11EdgeS000G003082P03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G003082P03AtanDown ^ 2) 4 1 q11EdgeS000G003082P03AtanH5 q11EdgeS000G003082P03AtanH4 q11EdgeS000G003082P03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_f89c95d4e99f1ec7 : q11EdgeS000G003082P03AtanH3 = N3.frac (144687321941864998792425468969698373592278595663855) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G003082P03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G003082P03AtanH3_exact : hsum (-q11EdgeS000G003082P03AtanDown ^ 2) 3 3 = q11EdgeS000G003082P03AtanH3 := by
  have hBridge1 : q11EdgeS000G003082P03AtanDown = N3.frac (3794322691) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3794322691 : Int) * (3794322691 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14396884683437481481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G003082P03AtanDown * q11EdgeS000G003082P03AtanDown) = N3.frac (14396884683437481481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G003082P03AtanDown ^ 2) = (q11EdgeS000G003082P03AtanDown * q11EdgeS000G003082P03AtanDown) := pow_two q11EdgeS000G003082P03AtanDown
  have hBridge8 : (q11EdgeS000G003082P03AtanDown ^ 2) = N3.frac (14396884683437481481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G003082P03AtanDown ^ 2)) = N3.frac (-14396884683437481481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14396884683437481481) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G003082P03AtanH3 = N3.frac (144687321941864998792425468969698373592278595663855) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_f89c95d4e99f1ec7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G003082P03AtanH4 = N3.frac (13298054443798769984434607) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_485937b5036e8170
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-14396884683437481481 : Int) * (13298054443798769984434607 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-191450556341444248475638459092193379818012967 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G003082P03AtanDown ^ 2)) * q11EdgeS000G003082P03AtanH4) = N3.frac (-191450556341444248475638459092193379818012967) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-191450556341444248475638459092193379818012967 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144687321941864998792425468969698373592278595663855 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G003082P03AtanDown ^ 2)) * q11EdgeS000G003082P03AtanH4)) = N3.frac (144687321941864998792425468969698373592278595663855) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144687321941864998792425468969698373592278595663855 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144687321941864998792425468969698373592278595663855 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G003082P03AtanDown ^ 2)) * q11EdgeS000G003082P03AtanH4)) = q11EdgeS000G003082P03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G003082P03AtanDown ^ 2) 3 2 q11EdgeS000G003082P03AtanH4 q11EdgeS000G003082P03AtanH3 q11EdgeS000G003082P03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_a374d11ec5f4153e : q11EdgeS000G003082P03AtanH2 = N3.frac (1224414600657974578281017900341711517889388102181856017250290954553467658493) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G003082P03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G003082P03AtanH2_exact : hsum (-q11EdgeS000G003082P03AtanDown ^ 2) 2 4 = q11EdgeS000G003082P03AtanH2 := by
  have hBridge1 : q11EdgeS000G003082P03AtanDown = N3.frac (3794322691) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3794322691 : Int) * (3794322691 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14396884683437481481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G003082P03AtanDown * q11EdgeS000G003082P03AtanDown) = N3.frac (14396884683437481481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G003082P03AtanDown ^ 2) = (q11EdgeS000G003082P03AtanDown * q11EdgeS000G003082P03AtanDown) := pow_two q11EdgeS000G003082P03AtanDown
  have hBridge8 : (q11EdgeS000G003082P03AtanDown ^ 2) = N3.frac (14396884683437481481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G003082P03AtanDown ^ 2)) = N3.frac (-14396884683437481481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14396884683437481481) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G003082P03AtanH2 = N3.frac (1224414600657974578281017900341711517889388102181856017250290954553467658493) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_a374d11ec5f4153e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G003082P03AtanH3 = N3.frac (144687321941864998792425468969698373592278595663855) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_f89c95d4e99f1ec7
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-14396884683437481481 : Int) * (144687321941864998792425468969698373592278595663855 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-2083046689152424041453534626202715811647670589584145596428588463569255 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G003082P03AtanDown ^ 2)) * q11EdgeS000G003082P03AtanH3) = N3.frac (-2083046689152424041453534626202715811647670589584145596428588463569255) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-2083046689152424041453534626202715811647670589584145596428588463569255 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1224414600657974578281017900341711517889388102181856017250290954553467658493 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G003082P03AtanDown ^ 2)) * q11EdgeS000G003082P03AtanH3)) = N3.frac (1224414600657974578281017900341711517889388102181856017250290954553467658493) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1224414600657974578281017900341711517889388102181856017250290954553467658493 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1224414600657974578281017900341711517889388102181856017250290954553467658493 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G003082P03AtanDown ^ 2)) * q11EdgeS000G003082P03AtanH3)) = q11EdgeS000G003082P03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G003082P03AtanDown ^ 2) 2 3 q11EdgeS000G003082P03AtanH3 q11EdgeS000G003082P03AtanH2 q11EdgeS000G003082P03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_bdb61d959d1db669 : q11EdgeS000G003082P03AtanH1 = N3.frac (2467047398732840755151609359380460647228960587907516483879556668639341123590168262575233568291877147) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G003082P03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G003082P03AtanH1_exact : hsum (-q11EdgeS000G003082P03AtanDown ^ 2) 1 5 = q11EdgeS000G003082P03AtanH1 := by
  have hBridge1 : q11EdgeS000G003082P03AtanDown = N3.frac (3794322691) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3794322691 : Int) * (3794322691 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14396884683437481481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G003082P03AtanDown * q11EdgeS000G003082P03AtanDown) = N3.frac (14396884683437481481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G003082P03AtanDown ^ 2) = (q11EdgeS000G003082P03AtanDown * q11EdgeS000G003082P03AtanDown) := pow_two q11EdgeS000G003082P03AtanDown
  have hBridge8 : (q11EdgeS000G003082P03AtanDown ^ 2) = N3.frac (14396884683437481481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G003082P03AtanDown ^ 2)) = N3.frac (-14396884683437481481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14396884683437481481) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G003082P03AtanH1 = N3.frac (2467047398732840755151609359380460647228960587907516483879556668639341123590168262575233568291877147) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_bdb61d959d1db669
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G003082P03AtanH2 = N3.frac (1224414600657974578281017900341711517889388102181856017250290954553467658493) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_a374d11ec5f4153e
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-14396884683437481481 : Int) * (1224414600657974578281017900341711517889388102181856017250290954553467658493 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-17627755810390014640711245372045137163135414417465409276388395322659686471572701287642119868133 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G003082P03AtanDown ^ 2)) * q11EdgeS000G003082P03AtanH2) = N3.frac (-17627755810390014640711245372045137163135414417465409276388395322659686471572701287642119868133) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-17627755810390014640711245372045137163135414417465409276388395322659686471572701287642119868133 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2467047398732840755151609359380460647228960587907516483879556668639341123590168262575233568291877147 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G003082P03AtanDown ^ 2)) * q11EdgeS000G003082P03AtanH2)) = N3.frac (2467047398732840755151609359380460647228960587907516483879556668639341123590168262575233568291877147) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2467047398732840755151609359380460647228960587907516483879556668639341123590168262575233568291877147 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2467047398732840755151609359380460647228960587907516483879556668639341123590168262575233568291877147 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G003082P03AtanDown ^ 2)) * q11EdgeS000G003082P03AtanH2)) = q11EdgeS000G003082P03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G003082P03AtanDown ^ 2) 1 4 q11EdgeS000G003082P03AtanH2 q11EdgeS000G003082P03AtanH1 q11EdgeS000G003082P03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_66653492d16ea638 : q11EdgeS000G003082P03AtanH0 = N3.frac (8947460309774230132041533315791610379671726922039011003614923246396522046510604292323082674582534546554778151601114524933133) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G003082P03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G003082P03AtanH0_exact : hsum (-q11EdgeS000G003082P03AtanDown ^ 2) 0 6 = q11EdgeS000G003082P03AtanH0 := by
  have hBridge1 : q11EdgeS000G003082P03AtanDown = N3.frac (3794322691) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3794322691 : Int) * (3794322691 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14396884683437481481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G003082P03AtanDown * q11EdgeS000G003082P03AtanDown) = N3.frac (14396884683437481481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G003082P03AtanDown ^ 2) = (q11EdgeS000G003082P03AtanDown * q11EdgeS000G003082P03AtanDown) := pow_two q11EdgeS000G003082P03AtanDown
  have hBridge8 : (q11EdgeS000G003082P03AtanDown ^ 2) = N3.frac (14396884683437481481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G003082P03AtanDown ^ 2)) = N3.frac (-14396884683437481481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14396884683437481481) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G003082P03AtanH0 = N3.frac (8947460309774230132041533315791610379671726922039011003614923246396522046510604292323082674582534546554778151601114524933133) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_66653492d16ea638
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G003082P03AtanH1 = N3.frac (2467047398732840755151609359380460647228960587907516483879556668639341123590168262575233568291877147) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_bdb61d959d1db669
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-14396884683437481481 : Int) * (2467047398732840755151609359380460647228960587907516483879556668639341123590168262575233568291877147 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-35517796908131116226615198825764880703650114248468343311424016821963777750447068638474533143039370626339284455539614707 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G003082P03AtanDown ^ 2)) * q11EdgeS000G003082P03AtanH1) = N3.frac (-35517796908131116226615198825764880703650114248468343311424016821963777750447068638474533143039370626339284455539614707) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-35517796908131116226615198825764880703650114248468343311424016821963777750447068638474533143039370626339284455539614707 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8947460309774230132041533315791610379671726922039011003614923246396522046510604292323082674582534546554778151601114524933133 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G003082P03AtanDown ^ 2)) * q11EdgeS000G003082P03AtanH1)) = N3.frac (8947460309774230132041533315791610379671726922039011003614923246396522046510604292323082674582534546554778151601114524933133) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8947460309774230132041533315791610379671726922039011003614923246396522046510604292323082674582534546554778151601114524933133 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8947460309774230132041533315791610379671726922039011003614923246396522046510604292323082674582534546554778151601114524933133 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G003082P03AtanDown ^ 2)) * q11EdgeS000G003082P03AtanH1)) = q11EdgeS000G003082P03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G003082P03AtanDown ^ 2) 0 5 q11EdgeS000G003082P03AtanH1 q11EdgeS000G003082P03AtanH0 q11EdgeS000G003082P03AtanH1_exact hBridge33
theorem q11EdgeS000G003082P03AtanP0_exact : (q11EdgeS000G003082P03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G003082P03AtanP0 := by
  have hBridge1 : q11EdgeS000G003082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G003082P03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_2c45f9aed69cc9ae : q11EdgeS000G003082P03AtanP1 = N3.frac (14396884683437481481) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G003082P03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G003082P03AtanP1_exact : (q11EdgeS000G003082P03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G003082P03AtanP1 := by
  have hBridge1 : q11EdgeS000G003082P03AtanP1 = N3.frac (14396884683437481481) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_2c45f9aed69cc9ae
  have hBridge2 : q11EdgeS000G003082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G003082P03AtanDown = N3.frac (3794322691) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3794322691 : Int) * (3794322691 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14396884683437481481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G003082P03AtanDown * q11EdgeS000G003082P03AtanDown) = N3.frac (14396884683437481481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G003082P03AtanDown ^ 2) = (q11EdgeS000G003082P03AtanDown * q11EdgeS000G003082P03AtanDown) := pow_two q11EdgeS000G003082P03AtanDown
  have hBridge10 : (q11EdgeS000G003082P03AtanDown ^ 2) = N3.frac (14396884683437481481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (14396884683437481481 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14396884683437481481 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G003082P03AtanP0 * (q11EdgeS000G003082P03AtanDown ^ 2)) = N3.frac (14396884683437481481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (14396884683437481481 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (14396884683437481481 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G003082P03AtanP0 * (q11EdgeS000G003082P03AtanDown ^ 2)) = q11EdgeS000G003082P03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G003082P03AtanDown ^ 2) 0 q11EdgeS000G003082P03AtanP0 q11EdgeS000G003082P03AtanP1 q11EdgeS000G003082P03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_156a0605b82e2207 : q11EdgeS000G003082P03AtanP2 = N3.frac (207270288588196751355001501092217953361) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G003082P03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G003082P03AtanP2_exact : (q11EdgeS000G003082P03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G003082P03AtanP2 := by
  have hBridge1 : q11EdgeS000G003082P03AtanP2 = N3.frac (207270288588196751355001501092217953361) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_156a0605b82e2207
  have hBridge2 : q11EdgeS000G003082P03AtanP1 = N3.frac (14396884683437481481) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_2c45f9aed69cc9ae
  have hBridge3 : q11EdgeS000G003082P03AtanDown = N3.frac (3794322691) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3794322691 : Int) * (3794322691 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14396884683437481481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G003082P03AtanDown * q11EdgeS000G003082P03AtanDown) = N3.frac (14396884683437481481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G003082P03AtanDown ^ 2) = (q11EdgeS000G003082P03AtanDown * q11EdgeS000G003082P03AtanDown) := pow_two q11EdgeS000G003082P03AtanDown
  have hBridge10 : (q11EdgeS000G003082P03AtanDown ^ 2) = N3.frac (14396884683437481481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (14396884683437481481 : Int) * (14396884683437481481 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (207270288588196751355001501092217953361 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G003082P03AtanP1 * (q11EdgeS000G003082P03AtanDown ^ 2)) = N3.frac (207270288588196751355001501092217953361) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (207270288588196751355001501092217953361 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (207270288588196751355001501092217953361 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G003082P03AtanP1 * (q11EdgeS000G003082P03AtanDown ^ 2)) = q11EdgeS000G003082P03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G003082P03AtanDown ^ 2) 1 q11EdgeS000G003082P03AtanP1 q11EdgeS000G003082P03AtanP2 q11EdgeS000G003082P03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_ff2eb2b7821b50c0 : q11EdgeS000G003082P03AtanP3 = N3.frac (2984046443107076416992042320418735236695635897374159207641) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G003082P03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G003082P03AtanP3_exact : (q11EdgeS000G003082P03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G003082P03AtanP3 := by
  have hBridge1 : q11EdgeS000G003082P03AtanP3 = N3.frac (2984046443107076416992042320418735236695635897374159207641) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_ff2eb2b7821b50c0
  have hBridge2 : q11EdgeS000G003082P03AtanP2 = N3.frac (207270288588196751355001501092217953361) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_156a0605b82e2207
  have hBridge3 : q11EdgeS000G003082P03AtanDown = N3.frac (3794322691) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3794322691 : Int) * (3794322691 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14396884683437481481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G003082P03AtanDown * q11EdgeS000G003082P03AtanDown) = N3.frac (14396884683437481481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G003082P03AtanDown ^ 2) = (q11EdgeS000G003082P03AtanDown * q11EdgeS000G003082P03AtanDown) := pow_two q11EdgeS000G003082P03AtanDown
  have hBridge10 : (q11EdgeS000G003082P03AtanDown ^ 2) = N3.frac (14396884683437481481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (207270288588196751355001501092217953361 : Int) * (14396884683437481481 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (2984046443107076416992042320418735236695635897374159207641 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G003082P03AtanP2 * (q11EdgeS000G003082P03AtanDown ^ 2)) = N3.frac (2984046443107076416992042320418735236695635897374159207641) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2984046443107076416992042320418735236695635897374159207641 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (2984046443107076416992042320418735236695635897374159207641 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G003082P03AtanP2 * (q11EdgeS000G003082P03AtanDown ^ 2)) = q11EdgeS000G003082P03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G003082P03AtanDown ^ 2) 2 q11EdgeS000G003082P03AtanP2 q11EdgeS000G003082P03AtanP3 q11EdgeS000G003082P03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_b148f4eadaef6bf4 : q11EdgeS000G003082P03AtanP4 = N3.frac (42960972531434364454006521048210119714967244815347484955110140644091571196321) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G003082P03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G003082P03AtanP4_exact : (q11EdgeS000G003082P03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G003082P03AtanP4 := by
  have hBridge1 : q11EdgeS000G003082P03AtanP4 = N3.frac (42960972531434364454006521048210119714967244815347484955110140644091571196321) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_b148f4eadaef6bf4
  have hBridge2 : q11EdgeS000G003082P03AtanP3 = N3.frac (2984046443107076416992042320418735236695635897374159207641) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_ff2eb2b7821b50c0
  have hBridge3 : q11EdgeS000G003082P03AtanDown = N3.frac (3794322691) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3794322691 : Int) * (3794322691 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14396884683437481481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G003082P03AtanDown * q11EdgeS000G003082P03AtanDown) = N3.frac (14396884683437481481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G003082P03AtanDown ^ 2) = (q11EdgeS000G003082P03AtanDown * q11EdgeS000G003082P03AtanDown) := pow_two q11EdgeS000G003082P03AtanDown
  have hBridge10 : (q11EdgeS000G003082P03AtanDown ^ 2) = N3.frac (14396884683437481481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2984046443107076416992042320418735236695635897374159207641 : Int) * (14396884683437481481 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (42960972531434364454006521048210119714967244815347484955110140644091571196321 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G003082P03AtanP3 * (q11EdgeS000G003082P03AtanDown ^ 2)) = N3.frac (42960972531434364454006521048210119714967244815347484955110140644091571196321) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (42960972531434364454006521048210119714967244815347484955110140644091571196321 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (42960972531434364454006521048210119714967244815347484955110140644091571196321 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G003082P03AtanP3 * (q11EdgeS000G003082P03AtanDown ^ 2)) = q11EdgeS000G003082P03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G003082P03AtanDown ^ 2) 3 q11EdgeS000G003082P03AtanP3 q11EdgeS000G003082P03AtanP4 q11EdgeS000G003082P03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_6a3ac18bb2566c15 : q11EdgeS000G003082P03AtanP5 = N3.frac (618504167423385767515978365676725906301836888300878537601105915664684498652813265317826452831401) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G003082P03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G003082P03AtanP5_exact : (q11EdgeS000G003082P03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G003082P03AtanP5 := by
  have hBridge1 : q11EdgeS000G003082P03AtanP5 = N3.frac (618504167423385767515978365676725906301836888300878537601105915664684498652813265317826452831401) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_6a3ac18bb2566c15
  have hBridge2 : q11EdgeS000G003082P03AtanP4 = N3.frac (42960972531434364454006521048210119714967244815347484955110140644091571196321) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_b148f4eadaef6bf4
  have hBridge3 : q11EdgeS000G003082P03AtanDown = N3.frac (3794322691) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3794322691 : Int) * (3794322691 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14396884683437481481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G003082P03AtanDown * q11EdgeS000G003082P03AtanDown) = N3.frac (14396884683437481481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G003082P03AtanDown ^ 2) = (q11EdgeS000G003082P03AtanDown * q11EdgeS000G003082P03AtanDown) := pow_two q11EdgeS000G003082P03AtanDown
  have hBridge10 : (q11EdgeS000G003082P03AtanDown ^ 2) = N3.frac (14396884683437481481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (42960972531434364454006521048210119714967244815347484955110140644091571196321 : Int) * (14396884683437481481 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (618504167423385767515978365676725906301836888300878537601105915664684498652813265317826452831401 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G003082P03AtanP4 * (q11EdgeS000G003082P03AtanDown ^ 2)) = N3.frac (618504167423385767515978365676725906301836888300878537601105915664684498652813265317826452831401) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (618504167423385767515978365676725906301836888300878537601105915664684498652813265317826452831401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (618504167423385767515978365676725906301836888300878537601105915664684498652813265317826452831401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G003082P03AtanP4 * (q11EdgeS000G003082P03AtanDown ^ 2)) = q11EdgeS000G003082P03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G003082P03AtanDown ^ 2) 4 q11EdgeS000G003082P03AtanP4 q11EdgeS000G003082P03AtanP5 q11EdgeS000G003082P03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_0dafa18425c19328 : q11EdgeS000G003082P03AtanP6 = N3.frac (8904533174619994251520042650177840036606422288663294948347101237324432025905068708181806037748307690616540952784881) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS000G003082P03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G003082P03AtanP6_exact : (q11EdgeS000G003082P03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G003082P03AtanP6 := by
  have hBridge1 : q11EdgeS000G003082P03AtanP6 = N3.frac (8904533174619994251520042650177840036606422288663294948347101237324432025905068708181806037748307690616540952784881) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_0dafa18425c19328
  have hBridge2 : q11EdgeS000G003082P03AtanP5 = N3.frac (618504167423385767515978365676725906301836888300878537601105915664684498652813265317826452831401) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_6a3ac18bb2566c15
  have hBridge3 : q11EdgeS000G003082P03AtanDown = N3.frac (3794322691) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3794322691 : Int) * (3794322691 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14396884683437481481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G003082P03AtanDown * q11EdgeS000G003082P03AtanDown) = N3.frac (14396884683437481481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G003082P03AtanDown ^ 2) = (q11EdgeS000G003082P03AtanDown * q11EdgeS000G003082P03AtanDown) := pow_two q11EdgeS000G003082P03AtanDown
  have hBridge10 : (q11EdgeS000G003082P03AtanDown ^ 2) = N3.frac (14396884683437481481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (618504167423385767515978365676725906301836888300878537601105915664684498652813265317826452831401 : Int) * (14396884683437481481 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (8904533174619994251520042650177840036606422288663294948347101237324432025905068708181806037748307690616540952784881 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G003082P03AtanP5 * (q11EdgeS000G003082P03AtanDown ^ 2)) = N3.frac (8904533174619994251520042650177840036606422288663294948347101237324432025905068708181806037748307690616540952784881) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8904533174619994251520042650177840036606422288663294948347101237324432025905068708181806037748307690616540952784881 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (8904533174619994251520042650177840036606422288663294948347101237324432025905068708181806037748307690616540952784881 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G003082P03AtanP5 * (q11EdgeS000G003082P03AtanDown ^ 2)) = q11EdgeS000G003082P03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G003082P03AtanDown ^ 2) 5 q11EdgeS000G003082P03AtanP5 q11EdgeS000G003082P03AtanP6 q11EdgeS000G003082P03AtanP5_exact hBridge19
def q11EdgeS000G003082P03AtanSeries : QI := ⟨((533552364676927452625511233987604362573248231172875727827760099232608415753189955131993394393535209565866779751949636156552991380960183907039359020218345878549 : Rat) / (45045 * 2 ^ 520)), ((533552364817546616074495104050422551428162562178092797333450907569758450649287413921253416570494558059514305997782822477053309909757916084894281096827027819499 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS000G003082P03AtanShifted : QI := ⟨((533552364676927452625511233987604362573248231172875727827760099232608415753189955131993394393535209565866779751949636156552991380960183907039359020218345878549 : Rat) / (45045 * 2 ^ 520)), ((533552364817546616074495104050422551428162562178092797333450907569758450649287413921253416570494558059514305997782822477053309909757916084894281096827027819499 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS000G003082P03AtanPositive : QI := ⟨((4622097891956413148352791984849461707540592324463591488386229352992265769958772464503020524703656697018917505054044060530966792838845872891447032298386657884263790739642093057 : Rat) / (859165191650390625 * 2 ^ 520)), ((4622097891959095246059053541409296692804098520194597547330653888573368866259117532005744066038139421984266688590188722193886430507367198390095872667615531566138895505742655999 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS000G003082P03AtanValue : QI := ⟨((430828629637 : Rat) / 274877906944), ((861657259275 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_9989564f26ecc2d1 : q11EdgeS000G003082P03AtanSeries.lo = N3.frac (533552364676927452625511233987604362573248231172875727827760099232608415753189955131993394393535209565866779751949636156552991380960183907039359020218345878549) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G003082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_bf27b2d22748160b : q11EdgeS000G003082P03AtanSeries.hi = N3.frac (533552364817546616074495104050422551428162562178092797333450907569758450649287413921253416570494558059514305997782822477053309909757916084894281096827027819499) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G003082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G003082P03AtanSeries_exact : atser q11EdgeS000G003082P03AtanRatio = q11EdgeS000G003082P03AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G003082P03AtanRatio q11EdgeS000G003082P03AtanDown q11EdgeS000G003082P03AtanUp q11EdgeS000G003082P03AtanH0 q11EdgeS000G003082P03AtanP6 q11EdgeS000G003082P03AtanSeries
    q11EdgeS000G003082P03AtanDown_exact q11EdgeS000G003082P03AtanUp_exact q11EdgeS000G003082P03AtanH0_exact q11EdgeS000G003082P03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G003082P03AtanDown = N3.frac (3794322691) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G003082P03AtanUp = N3.frac (948580673) (274877906944) := rfl
  have hBridge6 : q11EdgeS000G003082P03AtanH0 = N3.frac (8947460309774230132041533315791610379671726922039011003614923246396522046510604292323082674582534546554778151601114524933133) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_66653492d16ea638
  have hBridge7 : q11EdgeS000G003082P03AtanP6 = N3.frac (8904533174619994251520042650177840036606422288663294948347101237324432025905068708181806037748307690616540952784881) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_0dafa18425c19328
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (3794322691 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3794322691 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G003082P03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (3794322691 : Int) * (8947460309774230132041533315791610379671726922039011003614923246396522046510604292323082674582534546554778151601114524933133 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (33949551680198250477061116014540575891019558591448207438214786300025707584556943238483469695237479782284190615091146822843471799620903 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G003082P03AtanDown * q11EdgeS000G003082P03AtanH0) = N3.frac (33949551680198250477061116014540575891019558591448207438214786300025707584556943238483469695237479782284190615091146822843471799620903) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (3794322691 : Int) * (8904533174619994251520042650177840036606422288663294948347101237324432025905068708181806037748307690616540952784881 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (33786672277222909490832059068857553636264018726203292081339079168854268564578702011368284002389206417356149117082433620034771 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G003082P03AtanDown * q11EdgeS000G003082P03AtanP6) = N3.frac (33786672277222909490832059068857553636264018726203292081339079168854268564578702011368284002389206417356149117082433620034771) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (33786672277222909490832059068857553636264018726203292081339079168854268564578702011368284002389206417356149117082433620034771 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (33786672277222909490832059068857553636264018726203292081339079168854268564578702011368284002389206417356149117082433620034771 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G003082P03AtanDown * q11EdgeS000G003082P03AtanP6) / (13 : Rat)) = N3.frac (33786672277222909490832059068857553636264018726203292081339079168854268564578702011368284002389206417356149117082433620034771) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((33949551680198250477061116014540575891019558591448207438214786300025707584556943238483469695237479782284190615091146822843471799620903 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (33786672277222909490832059068857553636264018726203292081339079168854268564578702011368284002389206417356149117082433620034771 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (533552364676927452625511233987604362573248231172875727827760099232608415753189955131993394393535209565866779751949636156552991380960183907039359020218345878549 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G003082P03AtanDown * q11EdgeS000G003082P03AtanH0) - ((q11EdgeS000G003082P03AtanDown * q11EdgeS000G003082P03AtanP6) / (13 : Rat))) = N3.frac (533552364676927452625511233987604362573248231172875727827760099232608415753189955131993394393535209565866779751949636156552991380960183907039359020218345878549) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((33949551680198250477061116014540575891019558591448207438214786300025707584556943238483469695237479782284190615091146822843471799620903 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (33786672277222909490832059068857553636264018726203292081339079168854268564578702011368284002389206417356149117082433620034771 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (533552364676927452625511233987838504212129385935647193997107282079307725402962543946117074212175369647019310156888418364689548581432462020420740285205186841579 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G003082P03AtanDown * q11EdgeS000G003082P03AtanH0) + ((q11EdgeS000G003082P03AtanDown * q11EdgeS000G003082P03AtanP6) / (13 : Rat))) = N3.frac (533552364676927452625511233987838504212129385935647193997107282079307725402962543946117074212175369647019310156888418364689548581432462020420740285205186841579) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((948580673 : Int) * 1099511627776 - (3794322691 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS000G003082P03AtanUp - q11EdgeS000G003082P03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((533552364676927452625511233987838504212129385935647193997107282079307725402962543946117074212175369647019310156888418364689548581432462020420740285205186841579 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (533552364817546616074495104050422551428162562178092797333450907569758450649287413921253416570494558059514305997782822477053309909757916084894281096827027819499 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G003082P03AtanDown * q11EdgeS000G003082P03AtanH0) + ((q11EdgeS000G003082P03AtanDown * q11EdgeS000G003082P03AtanP6) / (13 : Rat))) + (q11EdgeS000G003082P03AtanUp - q11EdgeS000G003082P03AtanDown)) = N3.frac (533552364817546616074495104050422551428162562178092797333450907569758450649287413921253416570494558059514305997782822477053309909757916084894281096827027819499) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G003082P03AtanSeries.lo = N3.frac (533552364676927452625511233987604362573248231172875727827760099232608415753189955131993394393535209565866779751949636156552991380960183907039359020218345878549) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9989564f26ecc2d1
  have hBridge52 : q11EdgeS000G003082P03AtanSeries.hi = N3.frac (533552364817546616074495104050422551428162562178092797333450907569758450649287413921253416570494558059514305997782822477053309909757916084894281096827027819499) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bf27b2d22748160b
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (533552364676927452625511233987604362573248231172875727827760099232608415753189955131993394393535209565866779751949636156552991380960183907039359020218345878549 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (533552364676927452625511233987604362573248231172875727827760099232608415753189955131993394393535209565866779751949636156552991380960183907039359020218345878549 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G003082P03AtanDown * q11EdgeS000G003082P03AtanH0) - ((q11EdgeS000G003082P03AtanDown * q11EdgeS000G003082P03AtanP6) / (13 : Rat))) = q11EdgeS000G003082P03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (533552364817546616074495104050422551428162562178092797333450907569758450649287413921253416570494558059514305997782822477053309909757916084894281096827027819499 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (533552364817546616074495104050422551428162562178092797333450907569758450649287413921253416570494558059514305997782822477053309909757916084894281096827027819499 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G003082P03AtanDown * q11EdgeS000G003082P03AtanH0) + ((q11EdgeS000G003082P03AtanDown * q11EdgeS000G003082P03AtanP6) / (13 : Rat))) + (q11EdgeS000G003082P03AtanUp - q11EdgeS000G003082P03AtanDown)) = q11EdgeS000G003082P03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_b518e031b8cf3c21 : q11EdgeS000G003082P03AtanShifted.lo = N3.frac (533552364676927452625511233987604362573248231172875727827760099232608415753189955131993394393535209565866779751949636156552991380960183907039359020218345878549) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G003082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_166ec16104309476 : q11EdgeS000G003082P03AtanShifted.hi = N3.frac (533552364817546616074495104050422551428162562178092797333450907569758450649287413921253416570494558059514305997782822477053309909757916084894281096827027819499) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G003082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G003082P03AtanShifted_exact : atanS q11EdgeS000G003082P03AtanReduced = q11EdgeS000G003082P03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G003082P03AtanReduced q11EdgeS000G003082P03AtanRatio q11EdgeS000G003082P03AtanIndex q11EdgeS000G003082P03AtanSeries q11EdgeS000G003082P03AtanShifted
    q11EdgeS000G003082P03AtanIndex_exact q11EdgeS000G003082P03AtanRatio_exact q11EdgeS000G003082P03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G003082P03AtanSeries.lo = N3.frac (533552364676927452625511233987604362573248231172875727827760099232608415753189955131993394393535209565866779751949636156552991380960183907039359020218345878549) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9989564f26ecc2d1
  have hBridge5 : q11EdgeS000G003082P03AtanSeries.hi = N3.frac (533552364817546616074495104050422551428162562178092797333450907569758450649287413921253416570494558059514305997782822477053309909757916084894281096827027819499) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bf27b2d22748160b
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (533552364676927452625511233987604362573248231172875727827760099232608415753189955131993394393535209565866779751949636156552991380960183907039359020218345878549 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (533552364676927452625511233987604362573248231172875727827760099232608415753189955131993394393535209565866779751949636156552991380960183907039359020218345878549 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G003082P03AtanSeries.lo) = N3.frac (533552364676927452625511233987604362573248231172875727827760099232608415753189955131993394393535209565866779751949636156552991380960183907039359020218345878549) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (533552364817546616074495104050422551428162562178092797333450907569758450649287413921253416570494558059514305997782822477053309909757916084894281096827027819499 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (533552364817546616074495104050422551428162562178092797333450907569758450649287413921253416570494558059514305997782822477053309909757916084894281096827027819499 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G003082P03AtanSeries.hi) = N3.frac (533552364817546616074495104050422551428162562178092797333450907569758450649287413921253416570494558059514305997782822477053309909757916084894281096827027819499) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G003082P03AtanShifted.lo = N3.frac (533552364676927452625511233987604362573248231172875727827760099232608415753189955131993394393535209565866779751949636156552991380960183907039359020218345878549) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b518e031b8cf3c21
  have hBridge17 : q11EdgeS000G003082P03AtanShifted.hi = N3.frac (533552364817546616074495104050422551428162562178092797333450907569758450649287413921253416570494558059514305997782822477053309909757916084894281096827027819499) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_166ec16104309476
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (533552364676927452625511233987604362573248231172875727827760099232608415753189955131993394393535209565866779751949636156552991380960183907039359020218345878549 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (533552364676927452625511233987604362573248231172875727827760099232608415753189955131993394393535209565866779751949636156552991380960183907039359020218345878549 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G003082P03AtanSeries.lo) = q11EdgeS000G003082P03AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (533552364817546616074495104050422551428162562178092797333450907569758450649287413921253416570494558059514305997782822477053309909757916084894281096827027819499 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (533552364817546616074495104050422551428162562178092797333450907569758450649287413921253416570494558059514305997782822477053309909757916084894281096827027819499 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G003082P03AtanSeries.hi) = q11EdgeS000G003082P03AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G003082P03AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_f91c68473e5c335c : q11EdgeS000G003082P03AtanPositive.lo = N3.frac (4622097891956413148352791984849461707540592324463591488386229352992265769958772464503020524703656697018917505054044060530966792838845872891447032298386657884263790739642093057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G003082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_3033e88a3cc4f2a4 : q11EdgeS000G003082P03AtanPositive.hi = N3.frac (4622097891959095246059053541409296692804098520194597547330653888573368866259117532005744066038139421984266688590188722193886430507367198390095872667615531566138895505742655999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G003082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G003082P03AtanPositive_exact : atanP q11EdgeS000G003082P03AtanMagnitude = q11EdgeS000G003082P03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G003082P03AtanMagnitude q11EdgeS000G003082P03AtanReduced q11EdgeS000G003082P03AtanShifted q11EdgeS000G003082P03AtanPositive
    q11EdgeS000G003082P03AtanReduced_exact q11EdgeS000G003082P03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G003082P03AtanMagnitude = N3.frac (2226743017002966190599) (7684303962500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (7684303962500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7684303962499999999 rfl
  have hInt7 : (1 : Int) * 7684303962500000000 < (2226743017002966190599 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2219058713040466190598 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G003082P03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G003082P03AtanShifted.lo = N3.frac (533552364676927452625511233987604362573248231172875727827760099232608415753189955131993394393535209565866779751949636156552991380960183907039359020218345878549) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b518e031b8cf3c21
  have hBridge24 : q11EdgeS000G003082P03AtanShifted.hi = N3.frac (533552364817546616074495104050422551428162562178092797333450907569758450649287413921253416570494558059514305997782822477053309909757916084894281096827027819499) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_166ec16104309476
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (533552364817546616074495104050422551428162562178092797333450907569758450649287413921253416570494558059514305997782822477053309909757916084894281096827027819499 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4622097891956413148352791984849461707540592324463591488386229352992265769958772464503020524703656697018917505054044060530966792838845872891447032298386657884263790739642093057 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G003082P03AtanShifted.hi) = N3.frac (4622097891956413148352791984849461707540592324463591488386229352992265769958772464503020524703656697018917505054044060530966792838845872891447032298386657884263790739642093057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (533552364676927452625511233987604362573248231172875727827760099232608415753189955131993394393535209565866779751949636156552991380960183907039359020218345878549 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4622097891959095246059053541409296692804098520194597547330653888573368866259117532005744066038139421984266688590188722193886430507367198390095872667615531566138895505742655999 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G003082P03AtanShifted.lo) = N3.frac (4622097891959095246059053541409296692804098520194597547330653888573368866259117532005744066038139421984266688590188722193886430507367198390095872667615531566138895505742655999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G003082P03AtanPositive.lo = N3.frac (4622097891956413148352791984849461707540592324463591488386229352992265769958772464503020524703656697018917505054044060530966792838845872891447032298386657884263790739642093057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f91c68473e5c335c
  have hBridge46 : q11EdgeS000G003082P03AtanPositive.hi = N3.frac (4622097891959095246059053541409296692804098520194597547330653888573368866259117532005744066038139421984266688590188722193886430507367198390095872667615531566138895505742655999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3033e88a3cc4f2a4
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4622097891956413148352791984849461707540592324463591488386229352992265769958772464503020524703656697018917505054044060530966792838845872891447032298386657884263790739642093057 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4622097891956413148352791984849461707540592324463591488386229352992265769958772464503020524703656697018917505054044060530966792838845872891447032298386657884263790739642093057 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G003082P03AtanShifted.hi) = q11EdgeS000G003082P03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4622097891959095246059053541409296692804098520194597547330653888573368866259117532005744066038139421984266688590188722193886430507367198390095872667615531566138895505742655999 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4622097891959095246059053541409296692804098520194597547330653888573368866259117532005744066038139421984266688590188722193886430507367198390095872667615531566138895505742655999 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G003082P03AtanShifted.lo) = q11EdgeS000G003082P03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G003082P03AtanValue_exact : atanI q11EdgeS000G003082P03AtanArgument = q11EdgeS000G003082P03AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G003082P03AtanArgument q11EdgeS000G003082P03AtanMagnitude q11EdgeS000G003082P03AtanPositive q11EdgeS000G003082P03AtanValue
    q11EdgeS000G003082P03AtanMagnitude_exact q11EdgeS000G003082P03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G003082P03AtanArgument = N3.frac (2226743017002966190599) (7684303962500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (7684303962500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7684303962499999999 rfl
  have hInt7 : (0 : Int) * 7684303962500000000 ≤ (2226743017002966190599 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2226743017002966190599 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G003082P03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G003082P03AtanPositive.lo = N3.frac (4622097891956413148352791984849461707540592324463591488386229352992265769958772464503020524703656697018917505054044060530966792838845872891447032298386657884263790739642093057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f91c68473e5c335c
  have hBridge10 : q11EdgeS000G003082P03AtanPositive.hi = N3.frac (4622097891959095246059053541409296692804098520194597547330653888573368866259117532005744066038139421984266688590188722193886430507367198390095872667615531566138895505742655999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3033e88a3cc4f2a4
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1723314518548 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4622097891956413148352791984849461707540592324463591488386229352992265769958772464503020524703656697018917505054044060530966792838845872891447032298386657884263790739642093057 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2018225173593691697015844706112351244099999834602829046572784652935825458230594717491649349528472127997657072279559071965071609140108204389844604364090128320112748749737951232 rfl
  have hInt13 : (4622097891956413148352791984849461707540592324463591488386229352992265769958772464503020524703656697018917505054044060530966792838845872891447032298386657884263790739642093057 : Int) * 1099511627776 < ((1723314518548 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 930772425059942513679037891759632832131972984677368022272712540581981478950376589002688676647934927179576741450959796007132217282079946211899066141178710079887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS000G003082P03AtanPositive.lo) = N3.frac (1723314518548) 1099511627776 := root129_rdn_cert (1723314518548 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1723314518550 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4622097891959095246059053541409296692804098520194597547330653888573368866259117532005744066038139421984266688590188722193886430507367198390095872667615531566138895505742655999 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2018225189805977447036617497271036725127761119425457414098782938284107081461783656989631528955259058879419934958594037584875896706441416773720697716404119225878453218101428223 rfl
  have hInt17 : (4622097891959095246059053541409296692804098520194597547330653888573368866259117532005744066038139421984266688590188722193886430507367198390095872667615531566138895505742655999 : Int) * 1099511627776 ≤ (1723314518550 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 930772408847656763658265100600947351104211699854739654746714255233699855719187649504706497221147996297813878771924830387327929715746733828022972788864719174121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS000G003082P03AtanPositive.hi) = N3.frac (1723314518550) 1099511627776 := root129_rup_cert (1723314518550 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G003082P03AtanValue.lo = N3.frac (430828629637) (274877906944) := rfl
  have hBridge20 : q11EdgeS000G003082P03AtanValue.hi = N3.frac (861657259275) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1723314518548 : Int) * 274877906944 = (430828629637 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G003082P03AtanPositive.lo) = q11EdgeS000G003082P03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1723314518550 : Int) * 549755813888 = (861657259275 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G003082P03AtanPositive.hi) = q11EdgeS000G003082P03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G003082P03 : EV := ⟨⟨((-204285229541 : Rat) / 274877906944), ((-817140918159 : Rat) / 1099511627776)⟩, ⟨((634852718693 : Rat) / 1099511627776), ((1269705437391 : Rat) / 2199023255552)⟩, ⟨((430828629637 : Rat) / 274877906944), ((861657259275 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS000G003082P03AtU_exact : edge q11EdgeS000G003082P03U q11EdgeS000G003082Y = q11EdgeS000G003082P03 := by
  refine q11Edge082_exact q11EdgeS000G003082P03U q11EdgeS000G003082Y q11EdgeS000G003082P03LogArgument q11EdgeS000G003082P03AtanArgument q11EdgeS000G003082P03LogValue q11EdgeS000G003082P03AtanValue q11EdgeS000G003082P03
    q11EdgeS000G003082P03LogArgument_exact q11EdgeS000G003082P03AtanArgument_exact q11EdgeS000G003082P03LogValue_exact q11EdgeS000G003082P03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G003082P03U = N3.frac (2226743017002966190599) (1250009007994109661250) := rfl
  have hBridge5 : q11EdgeS000G003082Y = N3.frac (6147443170000000) (1000007206395287729) := rfl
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
  have hInt17 : 0 < (1250009007994109661250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1250009007994109661249 rfl
  have hInt18 : (0 : Int) * 1250009007994109661250 ≤ (2226743017002966190599 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2226743017002966190599 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G003082P03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1000007206395287729 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1000007206395287728 rfl
  have hInt22 : (0 : Int) * 1000007206395287729 ≤ (6147443170000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6147443170000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G003082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G003082P03LogValue.lo = N3.frac (634852718693) (549755813888) := rfl
  have hBridge25 : q11EdgeS000G003082P03LogValue.hi = N3.frac (1269705437391) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (634852718693 : Int) * (1099511627776 : Int) = (634852718693 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G003082P03LogValue.lo) = N3.frac (634852718693) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1269705437391 : Int) * (2199023255552 : Int) = (1269705437391 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G003082P03LogValue.hi) = N3.frac (1269705437391) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G003082P03AtanValue.lo = N3.frac (430828629637) (274877906944) := rfl
  have hBridge37 : q11EdgeS000G003082P03AtanValue.hi = N3.frac (861657259275) (549755813888) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((634852718693 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-464658909083 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G003082P03LogValue.lo) - (1 : Rat)) = N3.frac (-464658909083) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1250009007994109661250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1374399439114266510260835450880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (2226743017002966190599 : Int) * (-464658909083 : Int) * (1374399439114266510260835450880000 : Int) = (-1034675981088786390298863590310717 : Int) * 1250009007994109661250 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS000G003082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G003082P03LogValue.lo) - (1 : Rat))) = N3.frac (-1034675981088786390298863590310717) (1374399439114266510260835450880000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1000007206395287729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2147499123616041422282555392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (6147443170000000 : Int) * (430828629637 : Int) * (2147499123616041422282555392 : Int) = (20691363411737775228828125 : Int) * 1000007206395287729 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS000G003082Y * q11EdgeS000G003082P03AtanValue.lo) = N3.frac (20691363411737775228828125) (2147499123616041422282555392) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1374399439114266510260835450880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2147499123616041422282555392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (1374399439114266510260835450880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-1034675981088786390298863590310717 : Int) * 2147499123616041422282555392 + (20691363411737775228828125 : Int) * 1374399439114266510260835450880000) * (1374399439114266510260835450880000 : Int) = (-1021433508505274214152413590310717 : Int) * 1374399439114266510260835450880000 * 2147499123616041422282555392 := rfl
  have hBridge57 : ((q11EdgeS000G003082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G003082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS000G003082Y * q11EdgeS000G003082P03AtanValue.lo)) = N3.frac (-1021433508505274214152413590310717) (1374399439114266510260835450880000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1269705437391 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-929317818161 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G003082P03LogValue.hi) - (1 : Rat)) = N3.frac (-929317818161) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1250009007994109661250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2748798878228533020521670901760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (2226743017002966190599 : Int) * (-929317818161 : Int) * (2748798878228533020521670901760000 : Int) = (-2069351962166439065512712349668439 : Int) * 1250009007994109661250 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS000G003082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G003082P03LogValue.hi) - (1 : Rat))) = N3.frac (-2069351962166439065512712349668439) (2748798878228533020521670901760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1000007206395287729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4294998247232082844565110784 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (6147443170000000 : Int) * (861657259275 : Int) * (4294998247232082844565110784 : Int) = (41382726823523577357421875 : Int) * 1000007206395287729 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS000G003082Y * q11EdgeS000G003082P03AtanValue.hi) = N3.frac (41382726823523577357421875) (4294998247232082844565110784) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2748798878228533020521670901760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4294998247232082844565110784 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2748798878228533020521670901760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-2069351962166439065512712349668439 : Int) * 4294998247232082844565110784 + (41382726823523577357421875 : Int) * 2748798878228533020521670901760000) * (2748798878228533020521670901760000 : Int) = (-2042867016999383976003962349668439 : Int) * 2748798878228533020521670901760000 * 4294998247232082844565110784 := rfl
  have hBridge77 : ((q11EdgeS000G003082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G003082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS000G003082Y * q11EdgeS000G003082P03AtanValue.hi)) = N3.frac (-2042867016999383976003962349668439) (2748798878228533020521670901760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1374399439114266510260835450880000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-817140918164 : Int) * 1374399439114266510260835450880000 ≤ (-1021433508505274214152413590310717 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 333559221975724620083291496644608 rfl
  have hInt80 : (-1021433508505274214152413590310717 : Int) * 1099511627776 < ((-817140918164 : Int)+1) * 1374399439114266510260835450880000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1040840217138541890177543954235391 rfl
  have hBridge81 : (rdn ((q11EdgeS000G003082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G003082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS000G003082Y * q11EdgeS000G003082P03AtanValue.lo))) = N3.frac (-817140918164) 1099511627776 := root129_rdn_cert (-817140918164 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2748798878228533020521670901760000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-817140918159 : Int)-1) * 2748798878228533020521670901760000 < (-2042867016999383976003962349668439 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1947368053588715931758501178638335 rfl
  have hInt84 : (-2042867016999383976003962349668439 : Int) * 1099511627776 ≤ (-817140918159 : Int) * 2748798878228533020521670901760000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 801430824639817088763169723121664 rfl
  have hBridge85 : (rup ((q11EdgeS000G003082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G003082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS000G003082Y * q11EdgeS000G003082P03AtanValue.hi))) = N3.frac (-817140918159) 1099511627776 := root129_rup_cert (-817140918159 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G003082P03.g.lo = N3.frac (-204285229541) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-817140918164 : Int) * 274877906944 = (-204285229541 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G003082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G003082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS000G003082Y * q11EdgeS000G003082P03AtanValue.lo))) = q11EdgeS000G003082P03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G003082P03.g.hi = N3.frac (-817140918159) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-817140918159 : Int) * 1099511627776 = (-817140918159 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G003082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G003082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS000G003082Y * q11EdgeS000G003082P03AtanValue.hi))) = q11EdgeS000G003082P03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G003082P03.l.lo = N3.frac (634852718693) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (634852718693 : Int) * 1099511627776 = (634852718693 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G003082P03LogValue.lo) = q11EdgeS000G003082P03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G003082P03.l.hi = N3.frac (1269705437391) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1269705437391 : Int) * 2199023255552 = (1269705437391 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G003082P03LogValue.hi) = q11EdgeS000G003082P03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G003082P03.a.lo = N3.frac (430828629637) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (430828629637 : Int) * 274877906944 = (430828629637 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS000G003082P03AtanValue.lo = q11EdgeS000G003082P03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G003082P03.a.hi = N3.frac (861657259275) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (861657259275 : Int) * 549755813888 = (861657259275 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS000G003082P03AtanValue.hi = q11EdgeS000G003082P03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G003082P03_exact : edge (q11EdgeS000G003082X - pinnedEdge 3) q11EdgeS000G003082Y = q11EdgeS000G003082P03 := by
  rw [q11EdgeS000G003082P03U_exact]
  exact q11EdgeS000G003082P03AtU_exact

end Li2Lean.P0.Q11Data
end
