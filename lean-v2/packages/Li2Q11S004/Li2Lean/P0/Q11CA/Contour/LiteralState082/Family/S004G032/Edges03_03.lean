/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S004G032.Coordinates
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
def q11EdgeS004G032082P03U : Rat := ((121352804190836844111 : Rat) / 101111417452480851250)
def q11EdgeS004G032082P03LogArgument : Rat := ((24143930566429184568314941183246115380321 : Rat) / 10223518739249849275246363247924626562500)
def q11EdgeS004G032082P03AtanArgument : Rat := ((121352804190836844111 : Rat) / 97043430903125000000)
theorem q11EdgeS004G032082P03U_exact : q11EdgeS004G032082X - pinnedEdge 3 = q11EdgeS004G032082P03U := by
  have hBridge1 : q11EdgeS004G032082X = N3.frac (738189760394549504569) (404445669809923405000) := rfl
  have hBridge2 : pinnedEdge 3 = N3.frac (20) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (404445669809923405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (101111417452480851250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((738189760394549504569 : Int) * 32 - (20 : Int) * 404445669809923405000) * (101111417452480851250 : Int) = (121352804190836844111 : Int) * 404445669809923405000 * 32 := rfl
  have hBridge7 : (q11EdgeS004G032082X - pinnedEdge 3) = N3.frac (121352804190836844111) (101111417452480851250) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G032082P03U = N3.frac (121352804190836844111) (101111417452480851250) := rfl
  have hInt9 : (101111417452480851250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (101111417452480851250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (121352804190836844111 : Int) * 101111417452480851250 = (121352804190836844111 : Int) * 101111417452480851250 := rfl
  have hBridge12 : (q11EdgeS004G032082X - pinnedEdge 3) = q11EdgeS004G032082P03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G032082P03LogArgument_exact : q11EdgeS004G032082P03U ^ 2 + q11EdgeS004G032082Y ^ 2 = q11EdgeS004G032082P03LogArgument := by
  have hBridge1 : q11EdgeS004G032082P03U = N3.frac (121352804190836844111) (101111417452480851250) := rfl
  have hInt2 : (101111417452480851250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (101111417452480851250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (10223518739249849275246363247924626562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (121352804190836844111 : Int) * (121352804190836844111 : Int) * (10223518739249849275246363247924626562500 : Int) = (14726503084979588315180175558246115380321 : Int) * 101111417452480851250 * 101111417452480851250 := rfl
  have hBridge6 : (q11EdgeS004G032082P03U * q11EdgeS004G032082P03U) = N3.frac (14726503084979588315180175558246115380321) (10223518739249849275246363247924626562500) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G032082P03U ^ 2) = (q11EdgeS004G032082P03U * q11EdgeS004G032082P03U) := pow_two q11EdgeS004G032082P03U
  have hBridge8 : (q11EdgeS004G032082P03U ^ 2) = N3.frac (14726503084979588315180175558246115380321) (10223518739249849275246363247924626562500) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G032082Y = N3.frac (77634744722500000) (80889133961984681) := rfl
  have hInt10 : (80889133961984681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (80889133961984681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6543051993119903536157672478671761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (77634744722500000 : Int) * (77634744722500000 : Int) * (6543051993119903536157672478671761 : Int) = (6027153588127741602006250000000000 : Int) * 80889133961984681 * 80889133961984681 := rfl
  have hBridge14 : (q11EdgeS004G032082Y * q11EdgeS004G032082Y) = N3.frac (6027153588127741602006250000000000) (6543051993119903536157672478671761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G032082Y ^ 2) = (q11EdgeS004G032082Y * q11EdgeS004G032082Y) := pow_two q11EdgeS004G032082Y
  have hBridge16 : (q11EdgeS004G032082Y ^ 2) = N3.frac (6027153588127741602006250000000000) (6543051993119903536157672478671761) := hBridge15.trans hBridge14
  have hInt17 : (10223518739249849275246363247924626562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6543051993119903536157672478671761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (10223518739249849275246363247924626562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((14726503084979588315180175558246115380321 : Int) * 6543051993119903536157672478671761 + (6027153588127741602006250000000000 : Int) * 10223518739249849275246363247924626562500) * (10223518739249849275246363247924626562500 : Int) = (24143930566429184568314941183246115380321 : Int) * 10223518739249849275246363247924626562500 * 6543051993119903536157672478671761 := rfl
  have hBridge21 : ((q11EdgeS004G032082P03U ^ 2) + (q11EdgeS004G032082Y ^ 2)) = N3.frac (24143930566429184568314941183246115380321) (10223518739249849275246363247924626562500) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G032082P03LogArgument = N3.frac (24143930566429184568314941183246115380321) (10223518739249849275246363247924626562500) := rfl
  have hInt23 : (10223518739249849275246363247924626562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (10223518739249849275246363247924626562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (24143930566429184568314941183246115380321 : Int) * 10223518739249849275246363247924626562500 = (24143930566429184568314941183246115380321 : Int) * 10223518739249849275246363247924626562500 := rfl
  have hBridge26 : ((q11EdgeS004G032082P03U ^ 2) + (q11EdgeS004G032082Y ^ 2)) = q11EdgeS004G032082P03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G032082P03AtanArgument_exact : q11EdgeS004G032082P03U / q11EdgeS004G032082Y = q11EdgeS004G032082P03AtanArgument := by
  have hBridge1 : q11EdgeS004G032082P03U = N3.frac (121352804190836844111) (101111417452480851250) := rfl
  have hBridge2 : q11EdgeS004G032082Y = N3.frac (77634744722500000) (80889133961984681) := rfl
  have hInt3 : (101111417452480851250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (80889133961984681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (97043430903125000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (77634744722500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (121352804190836844111 : Int) * 80889133961984681 * (97043430903125000000 : Int) = (121352804190836844111 : Int) * 101111417452480851250 * (77634744722500000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G032082P03U / q11EdgeS004G032082Y) = N3.frac (121352804190836844111) (97043430903125000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G032082P03AtanArgument = N3.frac (121352804190836844111) (97043430903125000000) := rfl
  have hInt10 : (97043430903125000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (97043430903125000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (121352804190836844111 : Int) * 97043430903125000000 = (121352804190836844111 : Int) * 97043430903125000000 := rfl
  have hBridge13 : (q11EdgeS004G032082P03U / q11EdgeS004G032082Y) = q11EdgeS004G032082P03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G032082P03LogK : Int := 1
def q11EdgeS004G032082P03LogDown : Rat := ((649153512481 : Rat) / 549755813888)
def q11EdgeS004G032082P03LogUp : Rat := ((1298307024963 : Rat) / 1099511627776)
def q11EdgeS004G032082P03LogY : Rat := ((99397698593 : Rat) / 1198909326369)
theorem q11EdgeS004G032082P03LogK_exact : logRed q11EdgeS004G032082P03LogArgument = q11EdgeS004G032082P03LogK := by
  have hBridge1 : q11EdgeS004G032082P03LogArgument = N3.frac (24143930566429184568314941183246115380321) (10223518739249849275246363247924626562500) := rfl
  have hInt2 : (10223518739249849275246363247924626562500 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-1064148573464346435142784426466364598419 : Int) * 24143930566429184568314941183246115380321 + (2513100423188841404384812238955938096957 : Int) * 10223518739249849275246363247924626562500 = 1 := rfl
  have hBridge4 : q11EdgeS004G032082P03LogArgument.num = (24143930566429184568314941183246115380321 : Int) ∧ q11EdgeS004G032082P03LogArgument.den = (10223518739249849275246363247924626562500 : Nat) := N3.canonical hInt2 (-1064148573464346435142784426466364598419) (2513100423188841404384812238955938096957) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 134 ≤ 24143930566429184568314941183246115380321 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (24143930566429184568314941183246115380321 : Nat) < 2 ^ (134 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 24143930566429184568314941183246115380321 = 134 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 132 ≤ 10223518739249849275246363247924626562500 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (10223518739249849275246363247924626562500 : Nat) < 2 ^ (132 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 10223518739249849275246363247924626562500 = 132 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (10223518739249849275246363247924626562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (40894074956999397100985452991698506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (24143930566429184568314941183246115380321 : Int) * 1 * (40894074956999397100985452991698506250000 : Int) = (24143930566429184568314941183246115380321 : Int) * 10223518739249849275246363247924626562500 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS004G032082P03LogArgument / pow2z (2 : Int)) = N3.frac (24143930566429184568314941183246115380321) (40894074956999397100985452991698506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (40894074956999397100985452991698506250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40894074956999397100985452991698506249999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (24143930566429184568314941183246115380321 : Int) * 3 ≤ (4 : Int) * 40894074956999397100985452991698506250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 91144508128710034698996988417055678859037 rfl
  have hBridge42 : (q11EdgeS004G032082P03LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (40894074956999397100985452991698506250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40894074956999397100985452991698506249999 rfl
  have hInt44 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt45 : (24143930566429184568314941183246115380321 : Int) * 3 < (2 : Int) * 40894074956999397100985452991698506250000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9356358214711240497026082433658666359036 rfl
  have hBridge46 : (q11EdgeS004G032082P03LogArgument / pow2z (2 : Int)) < ((2 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge38] using N3.lt hInt43 hInt44 hInt45
  have hInt47 : (134 : Int) - 132 = 2 := rfl
  have he : (Nat.log2 q11EdgeS004G032082P03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G032082P03LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 24143930566429184568314941183246115380321 : Int) - (Nat.log2 10223518739249849275246363247924626562500 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_lower q11EdgeS004G032082P03LogArgument 2 he hBridge42 hBridge46
theorem q11EdgeS004G032082P03LogDown_exact : rdn (q11EdgeS004G032082P03LogArgument / pow2z q11EdgeS004G032082P03LogK) = q11EdgeS004G032082P03LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G032082P03LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G032082P03LogK]
  have hBridge8 : pow2z q11EdgeS004G032082P03LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G032082P03LogArgument = N3.frac (24143930566429184568314941183246115380321) (10223518739249849275246363247924626562500) := rfl
  have hInt10 : (10223518739249849275246363247924626562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (20447037478499698550492726495849253125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (24143930566429184568314941183246115380321 : Int) * 1 * (20447037478499698550492726495849253125000 : Int) = (24143930566429184568314941183246115380321 : Int) * 10223518739249849275246363247924626562500 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G032082P03LogArgument / pow2z q11EdgeS004G032082P03LogK) = N3.frac (24143930566429184568314941183246115380321) (20447037478499698550492726495849253125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (20447037478499698550492726495849253125000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1298307024962 : Int) * 20447037478499698550492726495849253125000 ≤ (24143930566429184568314941183246115380321 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7816760236265377766640755097020521146096 rfl
  have hInt18 : (24143930566429184568314941183246115380321 : Int) * 1099511627776 < ((1298307024962 : Int)+1) * 20447037478499698550492726495849253125000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12630277242234320783851971398828731978903 rfl
  have hBridge19 : (rdn (q11EdgeS004G032082P03LogArgument / pow2z q11EdgeS004G032082P03LogK)) = N3.frac (1298307024962) 1099511627776 := root129_rdn_cert (1298307024962 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G032082P03LogDown = N3.frac (649153512481) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1298307024962 : Int) * 549755813888 = (649153512481 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G032082P03LogArgument / pow2z q11EdgeS004G032082P03LogK)) = q11EdgeS004G032082P03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G032082P03LogUp_exact : rup (q11EdgeS004G032082P03LogArgument / pow2z q11EdgeS004G032082P03LogK) = q11EdgeS004G032082P03LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G032082P03LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G032082P03LogK]
  have hBridge8 : pow2z q11EdgeS004G032082P03LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G032082P03LogArgument = N3.frac (24143930566429184568314941183246115380321) (10223518739249849275246363247924626562500) := rfl
  have hInt10 : (10223518739249849275246363247924626562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (20447037478499698550492726495849253125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (24143930566429184568314941183246115380321 : Int) * 1 * (20447037478499698550492726495849253125000 : Int) = (24143930566429184568314941183246115380321 : Int) * 10223518739249849275246363247924626562500 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G032082P03LogArgument / pow2z q11EdgeS004G032082P03LogK) = N3.frac (24143930566429184568314941183246115380321) (20447037478499698550492726495849253125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (20447037478499698550492726495849253125000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1298307024963 : Int)-1) * 20447037478499698550492726495849253125000 < (24143930566429184568314941183246115380321 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7816760236265377766640755097020521146095 rfl
  have hInt18 : (24143930566429184568314941183246115380321 : Int) * 1099511627776 ≤ (1298307024963 : Int) * 20447037478499698550492726495849253125000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12630277242234320783851971398828731978904 rfl
  have hBridge19 : (rup (q11EdgeS004G032082P03LogArgument / pow2z q11EdgeS004G032082P03LogK)) = N3.frac (1298307024963) 1099511627776 := root129_rup_cert (1298307024963 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G032082P03LogUp = N3.frac (1298307024963) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1298307024963 : Int) * 1099511627776 = (1298307024963 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G032082P03LogArgument / pow2z q11EdgeS004G032082P03LogK)) = q11EdgeS004G032082P03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G032082P03LogY_exact : logCoordinate q11EdgeS004G032082P03LogDown = q11EdgeS004G032082P03LogY := by
  have hBridge1 : q11EdgeS004G032082P03LogDown = N3.frac (649153512481) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((649153512481 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (99397698593 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS004G032082P03LogDown - (1 : Rat)) = N3.frac (99397698593) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((649153512481 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1198909326369 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS004G032082P03LogDown + (1 : Rat)) = N3.frac (1198909326369) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1198909326369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1198909326369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (99397698593 : Int) * 549755813888 * (1198909326369 : Int) = (99397698593 : Int) * 549755813888 * (1198909326369 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G032082P03LogDown - (1 : Rat)) / (q11EdgeS004G032082P03LogDown + (1 : Rat))) = N3.frac (99397698593) (1198909326369) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G032082P03LogDown = ((q11EdgeS004G032082P03LogDown - (1 : Rat)) / (q11EdgeS004G032082P03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G032082P03LogDown = N3.frac (99397698593) (1198909326369) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G032082P03LogY = N3.frac (99397698593) (1198909326369) := rfl
  have hInt23 : (1198909326369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1198909326369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (99397698593 : Int) * 1198909326369 = (99397698593 : Int) * 1198909326369 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G032082P03LogDown = q11EdgeS004G032082P03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G032082P03LogH0 : Rat := ((789225089238393567850963114061389702003152896857603584498002724301597791776929763936355237692502149574678977863764323143684 : Rat) / 787413508098539253094361726482940356695901246111039759388160611522034782347605332476709547479991746868512204512580614722795)
def q11EdgeS004G032082P03LogH1 : Rat := ((183360224708439730677643686354916483503176470189320591270436450570195003254731144122939230570092761 : Rat) / 547810287364545841016988769129528715937603653402592799898342909213248203584035139206719907581527595)
def q11EdgeS004G032082P03LogH2 : Rat := ((76599499643710225256518925310762519833177994901863504126949357355724956704 : Rat) / 381116284970909311164761385188850404567718466281020126214203956484878444395)
def q11EdgeS004G032082P03LogH3 : Rat := ((7616323138357171140221158468478005015368006106685 : Rat) / 53029169411478955552797852493001132666869918950639)
def q11EdgeS004G032082P03LogH4 : Rat := ((588894015695204696799356 : Rat) / 5270406433800087648655257)
def q11EdgeS004G032082P03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G032082P03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G032082P03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G032082P03LogP1 : Rat := ((9879902485584874179649 : Rat) / 1437383572854569358724161)
def q11EdgeS004G032082P03LogP2 : Rat := ((97612473124666174947195060861550090725763201 : Rat) / 2066071535512167099459656590636407766241685153921)
def q11EdgeS004G032082P03LogP3 : Rat := ((964401715848476071798536414364974409428427039561206760214307296449 : Rat) / 2969737285487605022063075728744288866761442594397559425045745115466585281)
def q11EdgeS004G032082P03LogP4 : Rat := ((9528194909513676287634363784127475374023892084795289495583944263544922807208403925766401 : Rat) / 4268651589853603955976535863346977007306002494046177661545529162700635352602871214597817461674241)
def q11EdgeS004G032082P03LogP5 : Rat := ((94137636569641315676921914726471339785698548344564484730934956745328104161428062042588266199267739878482173249 : Rat) / 6135689673495111063072948518048885896331698021644465657570082687184686615695625967350983486857078547027367827370758036801)
def q11EdgeS004G032082P03LogP6 : Rat := ((930070669531484783277854949421739033227077712332025662861346155516720617764033025258061647909473535899719576036933207791279568009601 : Rat) / 8819339544815288853985685884402054325071735103998888353889454185535674768415111235167465672687661730585678553978718945644698069891006454445848961)
theorem q11EdgeS004G032082P03LogH6_exact : hsum (q11EdgeS004G032082P03LogY ^ 2) 6 0 = q11EdgeS004G032082P03LogH6 := by
  have hBridge1 : q11EdgeS004G032082P03LogY = N3.frac (99397698593) (1198909326369) := rfl
  have hInt2 : (1198909326369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1198909326369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1437383572854569358724161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (99397698593 : Int) * (99397698593 : Int) * (1437383572854569358724161 : Int) = (9879902485584874179649 : Int) * 1198909326369 * 1198909326369 := rfl
  have hBridge6 : (q11EdgeS004G032082P03LogY * q11EdgeS004G032082P03LogY) = N3.frac (9879902485584874179649) (1437383572854569358724161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G032082P03LogY ^ 2) = (q11EdgeS004G032082P03LogY * q11EdgeS004G032082P03LogY) := pow_two q11EdgeS004G032082P03LogY
  have hBridge8 : (q11EdgeS004G032082P03LogY ^ 2) = N3.frac (9879902485584874179649) (1437383572854569358724161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G032082P03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G032082P03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G032082P03LogH5_exact : hsum (q11EdgeS004G032082P03LogY ^ 2) 5 1 = q11EdgeS004G032082P03LogH5 := by
  have hBridge1 : q11EdgeS004G032082P03LogY = N3.frac (99397698593) (1198909326369) := rfl
  have hInt2 : (1198909326369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1198909326369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1437383572854569358724161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (99397698593 : Int) * (99397698593 : Int) * (1437383572854569358724161 : Int) = (9879902485584874179649 : Int) * 1198909326369 * 1198909326369 := rfl
  have hBridge6 : (q11EdgeS004G032082P03LogY * q11EdgeS004G032082P03LogY) = N3.frac (9879902485584874179649) (1437383572854569358724161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G032082P03LogY ^ 2) = (q11EdgeS004G032082P03LogY * q11EdgeS004G032082P03LogY) := pow_two q11EdgeS004G032082P03LogY
  have hBridge8 : (q11EdgeS004G032082P03LogY ^ 2) = N3.frac (9879902485584874179649) (1437383572854569358724161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G032082P03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G032082P03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1437383572854569358724161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9879902485584874179649 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1437383572854569358724161 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G032082P03LogY ^ 2) * q11EdgeS004G032082P03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G032082P03LogY ^ 2) * q11EdgeS004G032082P03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G032082P03LogY ^ 2) * q11EdgeS004G032082P03LogH6)) = q11EdgeS004G032082P03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G032082P03LogY ^ 2) 5 0 q11EdgeS004G032082P03LogH6 q11EdgeS004G032082P03LogH5 q11EdgeS004G032082P03LogH6_exact hBridge32
theorem q11EdgeS004G032082P03LogH4_exact : hsum (q11EdgeS004G032082P03LogY ^ 2) 4 2 = q11EdgeS004G032082P03LogH4 := by
  have hBridge1 : q11EdgeS004G032082P03LogY = N3.frac (99397698593) (1198909326369) := rfl
  have hInt2 : (1198909326369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1198909326369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1437383572854569358724161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (99397698593 : Int) * (99397698593 : Int) * (1437383572854569358724161 : Int) = (9879902485584874179649 : Int) * 1198909326369 * 1198909326369 := rfl
  have hBridge6 : (q11EdgeS004G032082P03LogY * q11EdgeS004G032082P03LogY) = N3.frac (9879902485584874179649) (1437383572854569358724161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G032082P03LogY ^ 2) = (q11EdgeS004G032082P03LogY * q11EdgeS004G032082P03LogY) := pow_two q11EdgeS004G032082P03LogY
  have hBridge8 : (q11EdgeS004G032082P03LogY ^ 2) = N3.frac (9879902485584874179649) (1437383572854569358724161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G032082P03LogH4 = N3.frac (588894015695204696799356) (5270406433800087648655257) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G032082P03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1437383572854569358724161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (15811219301400262945965771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9879902485584874179649 : Int) * (1 : Int) * (15811219301400262945965771 : Int) = (9879902485584874179649 : Int) * 1437383572854569358724161 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G032082P03LogY ^ 2) * q11EdgeS004G032082P03LogH5) = N3.frac (9879902485584874179649) (15811219301400262945965771) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (15811219301400262945965771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5270406433800087648655257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 15811219301400262945965771 + (9879902485584874179649 : Int) * 9) * (5270406433800087648655257 : Int) = (588894015695204696799356 : Int) * 9 * 15811219301400262945965771 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G032082P03LogY ^ 2) * q11EdgeS004G032082P03LogH5)) = N3.frac (588894015695204696799356) (5270406433800087648655257) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5270406433800087648655257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5270406433800087648655257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (588894015695204696799356 : Int) * 5270406433800087648655257 = (588894015695204696799356 : Int) * 5270406433800087648655257 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G032082P03LogY ^ 2) * q11EdgeS004G032082P03LogH5)) = q11EdgeS004G032082P03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G032082P03LogY ^ 2) 4 1 q11EdgeS004G032082P03LogH5 q11EdgeS004G032082P03LogH4 q11EdgeS004G032082P03LogH5_exact hBridge32
theorem q11EdgeS004G032082P03LogH3_exact : hsum (q11EdgeS004G032082P03LogY ^ 2) 3 3 = q11EdgeS004G032082P03LogH3 := by
  have hBridge1 : q11EdgeS004G032082P03LogY = N3.frac (99397698593) (1198909326369) := rfl
  have hInt2 : (1198909326369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1198909326369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1437383572854569358724161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (99397698593 : Int) * (99397698593 : Int) * (1437383572854569358724161 : Int) = (9879902485584874179649 : Int) * 1198909326369 * 1198909326369 := rfl
  have hBridge6 : (q11EdgeS004G032082P03LogY * q11EdgeS004G032082P03LogY) = N3.frac (9879902485584874179649) (1437383572854569358724161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G032082P03LogY ^ 2) = (q11EdgeS004G032082P03LogY * q11EdgeS004G032082P03LogY) := pow_two q11EdgeS004G032082P03LogY
  have hBridge8 : (q11EdgeS004G032082P03LogY ^ 2) = N3.frac (9879902485584874179649) (1437383572854569358724161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G032082P03LogH3 = N3.frac (7616323138357171140221158468478005015368006106685) (53029169411478955552797852493001132666869918950639) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G032082P03LogH4 = N3.frac (588894015695204696799356) (5270406433800087648655257) := rfl
  have hInt19 : (1437383572854569358724161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5270406433800087648655257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (7575595630211279364685407499000161809552845564377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9879902485584874179649 : Int) * (588894015695204696799356 : Int) * (7575595630211279364685407499000161809552845564377 : Int) = (5818215449413110790821567068263315116451506044 : Int) * 1437383572854569358724161 * 5270406433800087648655257 := rfl
  have hBridge23 : ((q11EdgeS004G032082P03LogY ^ 2) * q11EdgeS004G032082P03LogH4) = N3.frac (5818215449413110790821567068263315116451506044) (7575595630211279364685407499000161809552845564377) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7575595630211279364685407499000161809552845564377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (53029169411478955552797852493001132666869918950639 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 7575595630211279364685407499000161809552845564377 + (5818215449413110790821567068263315116451506044 : Int) * 7) * (53029169411478955552797852493001132666869918950639 : Int) = (7616323138357171140221158468478005015368006106685 : Int) * 7 * 7575595630211279364685407499000161809552845564377 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G032082P03LogY ^ 2) * q11EdgeS004G032082P03LogH4)) = N3.frac (7616323138357171140221158468478005015368006106685) (53029169411478955552797852493001132666869918950639) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (53029169411478955552797852493001132666869918950639 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (53029169411478955552797852493001132666869918950639 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (7616323138357171140221158468478005015368006106685 : Int) * 53029169411478955552797852493001132666869918950639 = (7616323138357171140221158468478005015368006106685 : Int) * 53029169411478955552797852493001132666869918950639 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G032082P03LogY ^ 2) * q11EdgeS004G032082P03LogH4)) = q11EdgeS004G032082P03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G032082P03LogY ^ 2) 3 2 q11EdgeS004G032082P03LogH4 q11EdgeS004G032082P03LogH3 q11EdgeS004G032082P03LogH4_exact hBridge32
theorem q11EdgeS004G032082P03LogH2_exact : hsum (q11EdgeS004G032082P03LogY ^ 2) 2 4 = q11EdgeS004G032082P03LogH2 := by
  have hBridge1 : q11EdgeS004G032082P03LogY = N3.frac (99397698593) (1198909326369) := rfl
  have hInt2 : (1198909326369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1198909326369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1437383572854569358724161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (99397698593 : Int) * (99397698593 : Int) * (1437383572854569358724161 : Int) = (9879902485584874179649 : Int) * 1198909326369 * 1198909326369 := rfl
  have hBridge6 : (q11EdgeS004G032082P03LogY * q11EdgeS004G032082P03LogY) = N3.frac (9879902485584874179649) (1437383572854569358724161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G032082P03LogY ^ 2) = (q11EdgeS004G032082P03LogY * q11EdgeS004G032082P03LogY) := pow_two q11EdgeS004G032082P03LogY
  have hBridge8 : (q11EdgeS004G032082P03LogY ^ 2) = N3.frac (9879902485584874179649) (1437383572854569358724161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G032082P03LogH2 = N3.frac (76599499643710225256518925310762519833177994901863504126949357355724956704) (381116284970909311164761385188850404567718466281020126214203956484878444395) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G032082P03LogH3 = N3.frac (7616323138357171140221158468478005015368006106685) (53029169411478955552797852493001132666869918950639) := rfl
  have hInt19 : (1437383572854569358724161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (53029169411478955552797852493001132666869918950639 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (76223256994181862232952277037770080913543693256204025242840791296975688879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9879902485584874179649 : Int) * (7616323138357171140221158468478005015368006106685 : Int) * (76223256994181862232952277037770080913543693256204025242840791296975688879 : Int) = (75248529905672604713329654598487783926860329131895776821713211749853565 : Int) * 1437383572854569358724161 * 53029169411478955552797852493001132666869918950639 := rfl
  have hBridge23 : ((q11EdgeS004G032082P03LogY ^ 2) * q11EdgeS004G032082P03LogH3) = N3.frac (75248529905672604713329654598487783926860329131895776821713211749853565) (76223256994181862232952277037770080913543693256204025242840791296975688879) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (76223256994181862232952277037770080913543693256204025242840791296975688879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (381116284970909311164761385188850404567718466281020126214203956484878444395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 76223256994181862232952277037770080913543693256204025242840791296975688879 + (75248529905672604713329654598487783926860329131895776821713211749853565 : Int) * 5) * (381116284970909311164761385188850404567718466281020126214203956484878444395 : Int) = (76599499643710225256518925310762519833177994901863504126949357355724956704 : Int) * 5 * 76223256994181862232952277037770080913543693256204025242840791296975688879 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G032082P03LogY ^ 2) * q11EdgeS004G032082P03LogH3)) = N3.frac (76599499643710225256518925310762519833177994901863504126949357355724956704) (381116284970909311164761385188850404567718466281020126214203956484878444395) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (381116284970909311164761385188850404567718466281020126214203956484878444395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (381116284970909311164761385188850404567718466281020126214203956484878444395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (76599499643710225256518925310762519833177994901863504126949357355724956704 : Int) * 381116284970909311164761385188850404567718466281020126214203956484878444395 = (76599499643710225256518925310762519833177994901863504126949357355724956704 : Int) * 381116284970909311164761385188850404567718466281020126214203956484878444395 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G032082P03LogY ^ 2) * q11EdgeS004G032082P03LogH3)) = q11EdgeS004G032082P03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G032082P03LogY ^ 2) 2 3 q11EdgeS004G032082P03LogH3 q11EdgeS004G032082P03LogH2 q11EdgeS004G032082P03LogH3_exact hBridge32
theorem q11EdgeS004G032082P03LogH1_exact : hsum (q11EdgeS004G032082P03LogY ^ 2) 1 5 = q11EdgeS004G032082P03LogH1 := by
  have hBridge1 : q11EdgeS004G032082P03LogY = N3.frac (99397698593) (1198909326369) := rfl
  have hInt2 : (1198909326369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1198909326369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1437383572854569358724161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (99397698593 : Int) * (99397698593 : Int) * (1437383572854569358724161 : Int) = (9879902485584874179649 : Int) * 1198909326369 * 1198909326369 := rfl
  have hBridge6 : (q11EdgeS004G032082P03LogY * q11EdgeS004G032082P03LogY) = N3.frac (9879902485584874179649) (1437383572854569358724161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G032082P03LogY ^ 2) = (q11EdgeS004G032082P03LogY * q11EdgeS004G032082P03LogY) := pow_two q11EdgeS004G032082P03LogY
  have hBridge8 : (q11EdgeS004G032082P03LogY ^ 2) = N3.frac (9879902485584874179649) (1437383572854569358724161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G032082P03LogH1 = N3.frac (183360224708439730677643686354916483503176470189320591270436450570195003254731144122939230570092761) (547810287364545841016988769129528715937603653402592799898342909213248203584035139206719907581527595) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G032082P03LogH2 = N3.frac (76599499643710225256518925310762519833177994901863504126949357355724956704) (381116284970909311164761385188850404567718466281020126214203956484878444395) := rfl
  have hInt19 : (1437383572854569358724161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (381116284970909311164761385188850404567718466281020126214203956484878444395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (547810287364545841016988769129528715937603653402592799898342909213248203584035139206719907581527595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9879902485584874179649 : Int) * (76599499643710225256518925310762519833177994901863504126949357355724956704 : Int) * (547810287364545841016988769129528715937603653402592799898342909213248203584035139206719907581527595 : Int) = (756795586924450338647429978406911523975252388456324637655480832445602060052764387365928042916896 : Int) * 1437383572854569358724161 * 381116284970909311164761385188850404567718466281020126214203956484878444395 := rfl
  have hBridge23 : ((q11EdgeS004G032082P03LogY ^ 2) * q11EdgeS004G032082P03LogH2) = N3.frac (756795586924450338647429978406911523975252388456324637655480832445602060052764387365928042916896) (547810287364545841016988769129528715937603653402592799898342909213248203584035139206719907581527595) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (547810287364545841016988769129528715937603653402592799898342909213248203584035139206719907581527595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (547810287364545841016988769129528715937603653402592799898342909213248203584035139206719907581527595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 547810287364545841016988769129528715937603653402592799898342909213248203584035139206719907581527595 + (756795586924450338647429978406911523975252388456324637655480832445602060052764387365928042916896 : Int) * 3) * (547810287364545841016988769129528715937603653402592799898342909213248203584035139206719907581527595 : Int) = (183360224708439730677643686354916483503176470189320591270436450570195003254731144122939230570092761 : Int) * 3 * 547810287364545841016988769129528715937603653402592799898342909213248203584035139206719907581527595 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G032082P03LogY ^ 2) * q11EdgeS004G032082P03LogH2)) = N3.frac (183360224708439730677643686354916483503176470189320591270436450570195003254731144122939230570092761) (547810287364545841016988769129528715937603653402592799898342909213248203584035139206719907581527595) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (547810287364545841016988769129528715937603653402592799898342909213248203584035139206719907581527595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (547810287364545841016988769129528715937603653402592799898342909213248203584035139206719907581527595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (183360224708439730677643686354916483503176470189320591270436450570195003254731144122939230570092761 : Int) * 547810287364545841016988769129528715937603653402592799898342909213248203584035139206719907581527595 = (183360224708439730677643686354916483503176470189320591270436450570195003254731144122939230570092761 : Int) * 547810287364545841016988769129528715937603653402592799898342909213248203584035139206719907581527595 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G032082P03LogY ^ 2) * q11EdgeS004G032082P03LogH2)) = q11EdgeS004G032082P03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G032082P03LogY ^ 2) 1 4 q11EdgeS004G032082P03LogH2 q11EdgeS004G032082P03LogH1 q11EdgeS004G032082P03LogH2_exact hBridge32
theorem q11EdgeS004G032082P03LogH0_exact : hsum (q11EdgeS004G032082P03LogY ^ 2) 0 6 = q11EdgeS004G032082P03LogH0 := by
  have hBridge1 : q11EdgeS004G032082P03LogY = N3.frac (99397698593) (1198909326369) := rfl
  have hInt2 : (1198909326369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1198909326369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1437383572854569358724161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (99397698593 : Int) * (99397698593 : Int) * (1437383572854569358724161 : Int) = (9879902485584874179649 : Int) * 1198909326369 * 1198909326369 := rfl
  have hBridge6 : (q11EdgeS004G032082P03LogY * q11EdgeS004G032082P03LogY) = N3.frac (9879902485584874179649) (1437383572854569358724161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G032082P03LogY ^ 2) = (q11EdgeS004G032082P03LogY * q11EdgeS004G032082P03LogY) := pow_two q11EdgeS004G032082P03LogY
  have hBridge8 : (q11EdgeS004G032082P03LogY ^ 2) = N3.frac (9879902485584874179649) (1437383572854569358724161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G032082P03LogH0 = N3.frac (789225089238393567850963114061389702003152896857603584498002724301597791776929763936355237692502149574678977863764323143684) (787413508098539253094361726482940356695901246111039759388160611522034782347605332476709547479991746868512204512580614722795) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G032082P03LogH1 = N3.frac (183360224708439730677643686354916483503176470189320591270436450570195003254731144122939230570092761) (547810287364545841016988769129528715937603653402592799898342909213248203584035139206719907581527595) := rfl
  have hInt19 : (1437383572854569358724161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (547810287364545841016988769129528715937603653402592799898342909213248203584035139206719907581527595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (787413508098539253094361726482940356695901246111039759388160611522034782347605332476709547479991746868512204512580614722795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9879902485584874179649 : Int) * (183360224708439730677643686354916483503176470189320591270436450570195003254731144122939230570092761 : Int) * (787413508098539253094361726482940356695901246111039759388160611522034782347605332476709547479991746868512204512580614722795 : Int) = (1811581139854314756601387578449345307251650746563825109842112779563009429324431459645690212510402706166773351183708420889 : Int) * 1437383572854569358724161 * 547810287364545841016988769129528715937603653402592799898342909213248203584035139206719907581527595 := rfl
  have hBridge23 : ((q11EdgeS004G032082P03LogY ^ 2) * q11EdgeS004G032082P03LogH1) = N3.frac (1811581139854314756601387578449345307251650746563825109842112779563009429324431459645690212510402706166773351183708420889) (787413508098539253094361726482940356695901246111039759388160611522034782347605332476709547479991746868512204512580614722795) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (787413508098539253094361726482940356695901246111039759388160611522034782347605332476709547479991746868512204512580614722795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (787413508098539253094361726482940356695901246111039759388160611522034782347605332476709547479991746868512204512580614722795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 787413508098539253094361726482940356695901246111039759388160611522034782347605332476709547479991746868512204512580614722795 + (1811581139854314756601387578449345307251650746563825109842112779563009429324431459645690212510402706166773351183708420889 : Int) * 1) * (787413508098539253094361726482940356695901246111039759388160611522034782347605332476709547479991746868512204512580614722795 : Int) = (789225089238393567850963114061389702003152896857603584498002724301597791776929763936355237692502149574678977863764323143684 : Int) * 1 * 787413508098539253094361726482940356695901246111039759388160611522034782347605332476709547479991746868512204512580614722795 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G032082P03LogY ^ 2) * q11EdgeS004G032082P03LogH1)) = N3.frac (789225089238393567850963114061389702003152896857603584498002724301597791776929763936355237692502149574678977863764323143684) (787413508098539253094361726482940356695901246111039759388160611522034782347605332476709547479991746868512204512580614722795) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (787413508098539253094361726482940356695901246111039759388160611522034782347605332476709547479991746868512204512580614722795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (787413508098539253094361726482940356695901246111039759388160611522034782347605332476709547479991746868512204512580614722795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (789225089238393567850963114061389702003152896857603584498002724301597791776929763936355237692502149574678977863764323143684 : Int) * 787413508098539253094361726482940356695901246111039759388160611522034782347605332476709547479991746868512204512580614722795 = (789225089238393567850963114061389702003152896857603584498002724301597791776929763936355237692502149574678977863764323143684 : Int) * 787413508098539253094361726482940356695901246111039759388160611522034782347605332476709547479991746868512204512580614722795 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G032082P03LogY ^ 2) * q11EdgeS004G032082P03LogH1)) = q11EdgeS004G032082P03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G032082P03LogY ^ 2) 0 5 q11EdgeS004G032082P03LogH1 q11EdgeS004G032082P03LogH0 q11EdgeS004G032082P03LogH1_exact hBridge32
theorem q11EdgeS004G032082P03LogP0_exact : (q11EdgeS004G032082P03LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G032082P03LogP0 := by
  have hBridge1 : q11EdgeS004G032082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G032082P03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G032082P03LogP1_exact : (q11EdgeS004G032082P03LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G032082P03LogP1 := by
  have hBridge1 : q11EdgeS004G032082P03LogP1 = N3.frac (9879902485584874179649) (1437383572854569358724161) := rfl
  have hBridge2 : q11EdgeS004G032082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G032082P03LogY = N3.frac (99397698593) (1198909326369) := rfl
  have hInt4 : (1198909326369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1198909326369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1437383572854569358724161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (99397698593 : Int) * (99397698593 : Int) * (1437383572854569358724161 : Int) = (9879902485584874179649 : Int) * 1198909326369 * 1198909326369 := rfl
  have hBridge8 : (q11EdgeS004G032082P03LogY * q11EdgeS004G032082P03LogY) = N3.frac (9879902485584874179649) (1437383572854569358724161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G032082P03LogY ^ 2) = (q11EdgeS004G032082P03LogY * q11EdgeS004G032082P03LogY) := pow_two q11EdgeS004G032082P03LogY
  have hBridge10 : (q11EdgeS004G032082P03LogY ^ 2) = N3.frac (9879902485584874179649) (1437383572854569358724161) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1437383572854569358724161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1437383572854569358724161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (9879902485584874179649 : Int) * (1437383572854569358724161 : Int) = (9879902485584874179649 : Int) * 1 * 1437383572854569358724161 := rfl
  have hBridge15 : (q11EdgeS004G032082P03LogP0 * (q11EdgeS004G032082P03LogY ^ 2)) = N3.frac (9879902485584874179649) (1437383572854569358724161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1437383572854569358724161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1437383572854569358724161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (9879902485584874179649 : Int) * 1437383572854569358724161 = (9879902485584874179649 : Int) * 1437383572854569358724161 := rfl
  have hBridge19 : (q11EdgeS004G032082P03LogP0 * (q11EdgeS004G032082P03LogY ^ 2)) = q11EdgeS004G032082P03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G032082P03LogY ^ 2) 0 q11EdgeS004G032082P03LogP0 q11EdgeS004G032082P03LogP1 q11EdgeS004G032082P03LogP0_exact hBridge19
theorem q11EdgeS004G032082P03LogP2_exact : (q11EdgeS004G032082P03LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G032082P03LogP2 := by
  have hBridge1 : q11EdgeS004G032082P03LogP2 = N3.frac (97612473124666174947195060861550090725763201) (2066071535512167099459656590636407766241685153921) := rfl
  have hBridge2 : q11EdgeS004G032082P03LogP1 = N3.frac (9879902485584874179649) (1437383572854569358724161) := rfl
  have hBridge3 : q11EdgeS004G032082P03LogY = N3.frac (99397698593) (1198909326369) := rfl
  have hInt4 : (1198909326369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1198909326369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1437383572854569358724161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (99397698593 : Int) * (99397698593 : Int) * (1437383572854569358724161 : Int) = (9879902485584874179649 : Int) * 1198909326369 * 1198909326369 := rfl
  have hBridge8 : (q11EdgeS004G032082P03LogY * q11EdgeS004G032082P03LogY) = N3.frac (9879902485584874179649) (1437383572854569358724161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G032082P03LogY ^ 2) = (q11EdgeS004G032082P03LogY * q11EdgeS004G032082P03LogY) := pow_two q11EdgeS004G032082P03LogY
  have hBridge10 : (q11EdgeS004G032082P03LogY ^ 2) = N3.frac (9879902485584874179649) (1437383572854569358724161) := hBridge9.trans hBridge8
  have hInt11 : (1437383572854569358724161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1437383572854569358724161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2066071535512167099459656590636407766241685153921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9879902485584874179649 : Int) * (9879902485584874179649 : Int) * (2066071535512167099459656590636407766241685153921 : Int) = (97612473124666174947195060861550090725763201 : Int) * 1437383572854569358724161 * 1437383572854569358724161 := rfl
  have hBridge15 : (q11EdgeS004G032082P03LogP1 * (q11EdgeS004G032082P03LogY ^ 2)) = N3.frac (97612473124666174947195060861550090725763201) (2066071535512167099459656590636407766241685153921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2066071535512167099459656590636407766241685153921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2066071535512167099459656590636407766241685153921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (97612473124666174947195060861550090725763201 : Int) * 2066071535512167099459656590636407766241685153921 = (97612473124666174947195060861550090725763201 : Int) * 2066071535512167099459656590636407766241685153921 := rfl
  have hBridge19 : (q11EdgeS004G032082P03LogP1 * (q11EdgeS004G032082P03LogY ^ 2)) = q11EdgeS004G032082P03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G032082P03LogY ^ 2) 1 q11EdgeS004G032082P03LogP1 q11EdgeS004G032082P03LogP2 q11EdgeS004G032082P03LogP1_exact hBridge19
theorem q11EdgeS004G032082P03LogP3_exact : (q11EdgeS004G032082P03LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G032082P03LogP3 := by
  have hBridge1 : q11EdgeS004G032082P03LogP3 = N3.frac (964401715848476071798536414364974409428427039561206760214307296449) (2969737285487605022063075728744288866761442594397559425045745115466585281) := rfl
  have hBridge2 : q11EdgeS004G032082P03LogP2 = N3.frac (97612473124666174947195060861550090725763201) (2066071535512167099459656590636407766241685153921) := rfl
  have hBridge3 : q11EdgeS004G032082P03LogY = N3.frac (99397698593) (1198909326369) := rfl
  have hInt4 : (1198909326369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1198909326369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1437383572854569358724161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (99397698593 : Int) * (99397698593 : Int) * (1437383572854569358724161 : Int) = (9879902485584874179649 : Int) * 1198909326369 * 1198909326369 := rfl
  have hBridge8 : (q11EdgeS004G032082P03LogY * q11EdgeS004G032082P03LogY) = N3.frac (9879902485584874179649) (1437383572854569358724161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G032082P03LogY ^ 2) = (q11EdgeS004G032082P03LogY * q11EdgeS004G032082P03LogY) := pow_two q11EdgeS004G032082P03LogY
  have hBridge10 : (q11EdgeS004G032082P03LogY ^ 2) = N3.frac (9879902485584874179649) (1437383572854569358724161) := hBridge9.trans hBridge8
  have hInt11 : (2066071535512167099459656590636407766241685153921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1437383572854569358724161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2969737285487605022063075728744288866761442594397559425045745115466585281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (97612473124666174947195060861550090725763201 : Int) * (9879902485584874179649 : Int) * (2969737285487605022063075728744288866761442594397559425045745115466585281 : Int) = (964401715848476071798536414364974409428427039561206760214307296449 : Int) * 2066071535512167099459656590636407766241685153921 * 1437383572854569358724161 := rfl
  have hBridge15 : (q11EdgeS004G032082P03LogP2 * (q11EdgeS004G032082P03LogY ^ 2)) = N3.frac (964401715848476071798536414364974409428427039561206760214307296449) (2969737285487605022063075728744288866761442594397559425045745115466585281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2969737285487605022063075728744288866761442594397559425045745115466585281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2969737285487605022063075728744288866761442594397559425045745115466585281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (964401715848476071798536414364974409428427039561206760214307296449 : Int) * 2969737285487605022063075728744288866761442594397559425045745115466585281 = (964401715848476071798536414364974409428427039561206760214307296449 : Int) * 2969737285487605022063075728744288866761442594397559425045745115466585281 := rfl
  have hBridge19 : (q11EdgeS004G032082P03LogP2 * (q11EdgeS004G032082P03LogY ^ 2)) = q11EdgeS004G032082P03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G032082P03LogY ^ 2) 2 q11EdgeS004G032082P03LogP2 q11EdgeS004G032082P03LogP3 q11EdgeS004G032082P03LogP2_exact hBridge19
theorem q11EdgeS004G032082P03LogP4_exact : (q11EdgeS004G032082P03LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G032082P03LogP4 := by
  have hBridge1 : q11EdgeS004G032082P03LogP4 = N3.frac (9528194909513676287634363784127475374023892084795289495583944263544922807208403925766401) (4268651589853603955976535863346977007306002494046177661545529162700635352602871214597817461674241) := rfl
  have hBridge2 : q11EdgeS004G032082P03LogP3 = N3.frac (964401715848476071798536414364974409428427039561206760214307296449) (2969737285487605022063075728744288866761442594397559425045745115466585281) := rfl
  have hBridge3 : q11EdgeS004G032082P03LogY = N3.frac (99397698593) (1198909326369) := rfl
  have hInt4 : (1198909326369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1198909326369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1437383572854569358724161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (99397698593 : Int) * (99397698593 : Int) * (1437383572854569358724161 : Int) = (9879902485584874179649 : Int) * 1198909326369 * 1198909326369 := rfl
  have hBridge8 : (q11EdgeS004G032082P03LogY * q11EdgeS004G032082P03LogY) = N3.frac (9879902485584874179649) (1437383572854569358724161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G032082P03LogY ^ 2) = (q11EdgeS004G032082P03LogY * q11EdgeS004G032082P03LogY) := pow_two q11EdgeS004G032082P03LogY
  have hBridge10 : (q11EdgeS004G032082P03LogY ^ 2) = N3.frac (9879902485584874179649) (1437383572854569358724161) := hBridge9.trans hBridge8
  have hInt11 : (2969737285487605022063075728744288866761442594397559425045745115466585281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1437383572854569358724161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4268651589853603955976535863346977007306002494046177661545529162700635352602871214597817461674241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (964401715848476071798536414364974409428427039561206760214307296449 : Int) * (9879902485584874179649 : Int) * (4268651589853603955976535863346977007306002494046177661545529162700635352602871214597817461674241 : Int) = (9528194909513676287634363784127475374023892084795289495583944263544922807208403925766401 : Int) * 2969737285487605022063075728744288866761442594397559425045745115466585281 * 1437383572854569358724161 := rfl
  have hBridge15 : (q11EdgeS004G032082P03LogP3 * (q11EdgeS004G032082P03LogY ^ 2)) = N3.frac (9528194909513676287634363784127475374023892084795289495583944263544922807208403925766401) (4268651589853603955976535863346977007306002494046177661545529162700635352602871214597817461674241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4268651589853603955976535863346977007306002494046177661545529162700635352602871214597817461674241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4268651589853603955976535863346977007306002494046177661545529162700635352602871214597817461674241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (9528194909513676287634363784127475374023892084795289495583944263544922807208403925766401 : Int) * 4268651589853603955976535863346977007306002494046177661545529162700635352602871214597817461674241 = (9528194909513676287634363784127475374023892084795289495583944263544922807208403925766401 : Int) * 4268651589853603955976535863346977007306002494046177661545529162700635352602871214597817461674241 := rfl
  have hBridge19 : (q11EdgeS004G032082P03LogP3 * (q11EdgeS004G032082P03LogY ^ 2)) = q11EdgeS004G032082P03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G032082P03LogY ^ 2) 3 q11EdgeS004G032082P03LogP3 q11EdgeS004G032082P03LogP4 q11EdgeS004G032082P03LogP3_exact hBridge19
theorem q11EdgeS004G032082P03LogP5_exact : (q11EdgeS004G032082P03LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G032082P03LogP5 := by
  have hBridge1 : q11EdgeS004G032082P03LogP5 = N3.frac (94137636569641315676921914726471339785698548344564484730934956745328104161428062042588266199267739878482173249) (6135689673495111063072948518048885896331698021644465657570082687184686615695625967350983486857078547027367827370758036801) := rfl
  have hBridge2 : q11EdgeS004G032082P03LogP4 = N3.frac (9528194909513676287634363784127475374023892084795289495583944263544922807208403925766401) (4268651589853603955976535863346977007306002494046177661545529162700635352602871214597817461674241) := rfl
  have hBridge3 : q11EdgeS004G032082P03LogY = N3.frac (99397698593) (1198909326369) := rfl
  have hInt4 : (1198909326369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1198909326369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1437383572854569358724161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (99397698593 : Int) * (99397698593 : Int) * (1437383572854569358724161 : Int) = (9879902485584874179649 : Int) * 1198909326369 * 1198909326369 := rfl
  have hBridge8 : (q11EdgeS004G032082P03LogY * q11EdgeS004G032082P03LogY) = N3.frac (9879902485584874179649) (1437383572854569358724161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G032082P03LogY ^ 2) = (q11EdgeS004G032082P03LogY * q11EdgeS004G032082P03LogY) := pow_two q11EdgeS004G032082P03LogY
  have hBridge10 : (q11EdgeS004G032082P03LogY ^ 2) = N3.frac (9879902485584874179649) (1437383572854569358724161) := hBridge9.trans hBridge8
  have hInt11 : (4268651589853603955976535863346977007306002494046177661545529162700635352602871214597817461674241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1437383572854569358724161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6135689673495111063072948518048885896331698021644465657570082687184686615695625967350983486857078547027367827370758036801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9528194909513676287634363784127475374023892084795289495583944263544922807208403925766401 : Int) * (9879902485584874179649 : Int) * (6135689673495111063072948518048885896331698021644465657570082687184686615695625967350983486857078547027367827370758036801 : Int) = (94137636569641315676921914726471339785698548344564484730934956745328104161428062042588266199267739878482173249 : Int) * 4268651589853603955976535863346977007306002494046177661545529162700635352602871214597817461674241 * 1437383572854569358724161 := rfl
  have hBridge15 : (q11EdgeS004G032082P03LogP4 * (q11EdgeS004G032082P03LogY ^ 2)) = N3.frac (94137636569641315676921914726471339785698548344564484730934956745328104161428062042588266199267739878482173249) (6135689673495111063072948518048885896331698021644465657570082687184686615695625967350983486857078547027367827370758036801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6135689673495111063072948518048885896331698021644465657570082687184686615695625967350983486857078547027367827370758036801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (6135689673495111063072948518048885896331698021644465657570082687184686615695625967350983486857078547027367827370758036801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (94137636569641315676921914726471339785698548344564484730934956745328104161428062042588266199267739878482173249 : Int) * 6135689673495111063072948518048885896331698021644465657570082687184686615695625967350983486857078547027367827370758036801 = (94137636569641315676921914726471339785698548344564484730934956745328104161428062042588266199267739878482173249 : Int) * 6135689673495111063072948518048885896331698021644465657570082687184686615695625967350983486857078547027367827370758036801 := rfl
  have hBridge19 : (q11EdgeS004G032082P03LogP4 * (q11EdgeS004G032082P03LogY ^ 2)) = q11EdgeS004G032082P03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G032082P03LogY ^ 2) 4 q11EdgeS004G032082P03LogP4 q11EdgeS004G032082P03LogP5 q11EdgeS004G032082P03LogP4_exact hBridge19
theorem q11EdgeS004G032082P03LogP6_exact : (q11EdgeS004G032082P03LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G032082P03LogP6 := by
  have hBridge1 : q11EdgeS004G032082P03LogP6 = N3.frac (930070669531484783277854949421739033227077712332025662861346155516720617764033025258061647909473535899719576036933207791279568009601) (8819339544815288853985685884402054325071735103998888353889454185535674768415111235167465672687661730585678553978718945644698069891006454445848961) := rfl
  have hBridge2 : q11EdgeS004G032082P03LogP5 = N3.frac (94137636569641315676921914726471339785698548344564484730934956745328104161428062042588266199267739878482173249) (6135689673495111063072948518048885896331698021644465657570082687184686615695625967350983486857078547027367827370758036801) := rfl
  have hBridge3 : q11EdgeS004G032082P03LogY = N3.frac (99397698593) (1198909326369) := rfl
  have hInt4 : (1198909326369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1198909326369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1437383572854569358724161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (99397698593 : Int) * (99397698593 : Int) * (1437383572854569358724161 : Int) = (9879902485584874179649 : Int) * 1198909326369 * 1198909326369 := rfl
  have hBridge8 : (q11EdgeS004G032082P03LogY * q11EdgeS004G032082P03LogY) = N3.frac (9879902485584874179649) (1437383572854569358724161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G032082P03LogY ^ 2) = (q11EdgeS004G032082P03LogY * q11EdgeS004G032082P03LogY) := pow_two q11EdgeS004G032082P03LogY
  have hBridge10 : (q11EdgeS004G032082P03LogY ^ 2) = N3.frac (9879902485584874179649) (1437383572854569358724161) := hBridge9.trans hBridge8
  have hInt11 : (6135689673495111063072948518048885896331698021644465657570082687184686615695625967350983486857078547027367827370758036801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1437383572854569358724161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8819339544815288853985685884402054325071735103998888353889454185535674768415111235167465672687661730585678553978718945644698069891006454445848961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (94137636569641315676921914726471339785698548344564484730934956745328104161428062042588266199267739878482173249 : Int) * (9879902485584874179649 : Int) * (8819339544815288853985685884402054325071735103998888353889454185535674768415111235167465672687661730585678553978718945644698069891006454445848961 : Int) = (930070669531484783277854949421739033227077712332025662861346155516720617764033025258061647909473535899719576036933207791279568009601 : Int) * 6135689673495111063072948518048885896331698021644465657570082687184686615695625967350983486857078547027367827370758036801 * 1437383572854569358724161 := rfl
  have hBridge15 : (q11EdgeS004G032082P03LogP5 * (q11EdgeS004G032082P03LogY ^ 2)) = N3.frac (930070669531484783277854949421739033227077712332025662861346155516720617764033025258061647909473535899719576036933207791279568009601) (8819339544815288853985685884402054325071735103998888353889454185535674768415111235167465672687661730585678553978718945644698069891006454445848961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (8819339544815288853985685884402054325071735103998888353889454185535674768415111235167465672687661730585678553978718945644698069891006454445848961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (8819339544815288853985685884402054325071735103998888353889454185535674768415111235167465672687661730585678553978718945644698069891006454445848961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (930070669531484783277854949421739033227077712332025662861346155516720617764033025258061647909473535899719576036933207791279568009601 : Int) * 8819339544815288853985685884402054325071735103998888353889454185535674768415111235167465672687661730585678553978718945644698069891006454445848961 = (930070669531484783277854949421739033227077712332025662861346155516720617764033025258061647909473535899719576036933207791279568009601 : Int) * 8819339544815288853985685884402054325071735103998888353889454185535674768415111235167465672687661730585678553978718945644698069891006454445848961 := rfl
  have hBridge19 : (q11EdgeS004G032082P03LogP5 * (q11EdgeS004G032082P03LogY ^ 2)) = q11EdgeS004G032082P03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G032082P03LogY ^ 2) 5 q11EdgeS004G032082P03LogP5 q11EdgeS004G032082P03LogP6 q11EdgeS004G032082P03LogP5_exact hBridge19
def q11EdgeS004G032082P03LogPositive : QI := ⟨((472428371313 : Rat) / 549755813888), ((944856742627 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G032082P03LogPositive_exact : logPos q11EdgeS004G032082P03LogArgument q11EdgeS004G032082P03LogK = q11EdgeS004G032082P03LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G032082P03LogArgument q11EdgeS004G032082P03LogK q11EdgeS004G032082P03LogDown q11EdgeS004G032082P03LogUp q11EdgeS004G032082P03LogY q11EdgeS004G032082P03LogH0 q11EdgeS004G032082P03LogP6 q11EdgeS004G032082P03LogPositive
    q11EdgeS004G032082P03LogDown_exact q11EdgeS004G032082P03LogUp_exact q11EdgeS004G032082P03LogY_exact q11EdgeS004G032082P03LogH0_exact q11EdgeS004G032082P03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G032082P03LogDown = N3.frac (649153512481) (549755813888) := rfl
  have hBridge5 : q11EdgeS004G032082P03LogUp = N3.frac (1298307024963) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G032082P03LogY = N3.frac (99397698593) (1198909326369) := rfl
  have hBridge7 : q11EdgeS004G032082P03LogH0 = N3.frac (789225089238393567850963114061389702003152896857603584498002724301597791776929763936355237692502149574678977863764323143684) (787413508098539253094361726482940356695901246111039759388160611522034782347605332476709547479991746868512204512580614722795) := rfl
  have hBridge8 : q11EdgeS004G032082P03LogP6 = N3.frac (930070669531484783277854949421739033227077712332025662861346155516720617764033025258061647909473535899719576036933207791279568009601) (8819339544815288853985685884402054325071735103998888353889454185535674768415111235167465672687661730585678553978718945644698069891006454445848961) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (649153512481 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 649153512480 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G032082P03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (1198909326369 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1198909326368 rfl
  have hInt15 : (0 : Int) * 1198909326369 ≤ (99397698593 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 99397698593 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS004G032082P03LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (1198909326369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (787413508098539253094361726482940356695901246111039759388160611522034782347605332476709547479991746868512204512580614722795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (944037398568270822000265616289677850616687541558334358902235482353861820704555041559924121950907726743807532329433186783114077118881355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (99397698593 : Int) * (789225089238393567850963114061389702003152896857603584498002724301597791776929763936355237692502149574678977863764323143684 : Int) * (944037398568270822000265616289677850616687541558334358902235482353861820704555041559924121950907726743807532329433186783114077118881355 : Int) = (78447157542151371780759926356234693698423479977546897932208882000623093735357638566676479151136201479428544186435765208222556463636612 : Int) * 1198909326369 * 787413508098539253094361726482940356695901246111039759388160611522034782347605332476709547479991746868512204512580614722795 := rfl
  have hBridge21 : (q11EdgeS004G032082P03LogY * q11EdgeS004G032082P03LogH0) = N3.frac (78447157542151371780759926356234693698423479977546897932208882000623093735357638566676479151136201479428544186435765208222556463636612) (944037398568270822000265616289677850616687541558334358902235482353861820704555041559924121950907726743807532329433186783114077118881355) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (944037398568270822000265616289677850616687541558334358902235482353861820704555041559924121950907726743807532329433186783114077118881355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (944037398568270822000265616289677850616687541558334358902235482353861820704555041559924121950907726743807532329433186783114077118881355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (78447157542151371780759926356234693698423479977546897932208882000623093735357638566676479151136201479428544186435765208222556463636612 : Int) * (944037398568270822000265616289677850616687541558334358902235482353861820704555041559924121950907726743807532329433186783114077118881355 : Int) = (156894315084302743561519852712469387396846959955093795864417764001246187470715277133352958302272402958857088372871530416445112927273224 : Int) * 1 * 944037398568270822000265616289677850616687541558334358902235482353861820704555041559924121950907726743807532329433186783114077118881355 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS004G032082P03LogY * q11EdgeS004G032082P03LogH0)) = N3.frac (156894315084302743561519852712469387396846959955093795864417764001246187470715277133352958302272402958857088372871530416445112927273224) (944037398568270822000265616289677850616687541558334358902235482353861820704555041559924121950907726743807532329433186783114077118881355) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (1198909326369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (8819339544815288853985685884402054325071735103998888353889454185535674768415111235167465672687661730585678553978718945644698069891006454445848961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (10573588432693981046464132664436898955231496881137317394486444798673663380018431088714829812546895967154216638989395935884462889389421029551103863020828552609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (99397698593 : Int) * (930070669531484783277854949421739033227077712332025662861346155516720617764033025258061647909473535899719576036933207791279568009601 : Int) * (10573588432693981046464132664436898955231496881137317394486444798673663380018431088714829812546895967154216638989395935884462889389421029551103863020828552609 : Int) = (92446884080280233012018152834195276066608282576566645978233119116290300136298116240698767722318739070670291492140832424110245754817565128191393 : Int) * 1198909326369 * 8819339544815288853985685884402054325071735103998888353889454185535674768415111235167465672687661730585678553978718945644698069891006454445848961 := rfl
  have hBridge31 : (q11EdgeS004G032082P03LogY * q11EdgeS004G032082P03LogP6) = N3.frac (92446884080280233012018152834195276066608282576566645978233119116290300136298116240698767722318739070670291492140832424110245754817565128191393) (10573588432693981046464132664436898955231496881137317394486444798673663380018431088714829812546895967154216638989395935884462889389421029551103863020828552609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (1198909326369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1198909326369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1437383572854569358724161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (99397698593 : Int) * (99397698593 : Int) * (1437383572854569358724161 : Int) = (9879902485584874179649 : Int) * 1198909326369 * 1198909326369 := rfl
  have hBridge36 : (q11EdgeS004G032082P03LogY * q11EdgeS004G032082P03LogY) = N3.frac (9879902485584874179649) (1437383572854569358724161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS004G032082P03LogY ^ 2) = (q11EdgeS004G032082P03LogY * q11EdgeS004G032082P03LogY) := pow_two q11EdgeS004G032082P03LogY
  have hBridge38 : (q11EdgeS004G032082P03LogY ^ 2) = N3.frac (9879902485584874179649) (1437383572854569358724161) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1437383572854569358724161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1437383572854569358724161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 1437383572854569358724161 - (9879902485584874179649 : Int) * 1) * (1437383572854569358724161 : Int) = (1427503670368984484544512 : Int) * 1 * 1437383572854569358724161 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS004G032082P03LogY ^ 2)) = N3.frac (1427503670368984484544512) (1437383572854569358724161) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (10573588432693981046464132664436898955231496881137317394486444798673663380018431088714829812546895967154216638989395935884462889389421029551103863020828552609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1437383572854569358724161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (10500910530559437637875984531627717296038680282942486362541527128927651262852253224658942663752058481287495323764823483916656015043689233383635110067938787328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1427503670368984484544512 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (92446884080280233012018152834195276066608282576566645978233119116290300136298116240698767722318739070670291492140832424110245754817565128191393 : Int) * 1437383572854569358724161 * (10500910530559437637875984531627717296038680282942486362541527128927651262852253224658942663752058481287495323764823483916656015043689233383635110067938787328 : Int) = (92446884080280233012018152834195276066608282576566645978233119116290300136298116240698767722318739070670291492140832424110245754817565128191393 : Int) * 10573588432693981046464132664436898955231496881137317394486444798673663380018431088714829812546895967154216638989395935884462889389421029551103863020828552609 * (1427503670368984484544512 : Int) := rfl
  have hBridge49 : ((q11EdgeS004G032082P03LogY * q11EdgeS004G032082P03LogP6) / ((1 : Rat) - (q11EdgeS004G032082P03LogY ^ 2))) = N3.frac (92446884080280233012018152834195276066608282576566645978233119116290300136298116240698767722318739070670291492140832424110245754817565128191393) (10500910530559437637875984531627717296038680282942486362541527128927651262852253224658942663752058481287495323764823483916656015043689233383635110067938787328) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (10500910530559437637875984531627717296038680282942486362541527128927651262852253224658942663752058481287495323764823483916656015043689233383635110067938787328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (5250455265279718818937992265813858648019340141471243181270763564463825631426126612329471331876029240643747661882411741958328007521844616691817555033969393664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (92446884080280233012018152834195276066608282576566645978233119116290300136298116240698767722318739070670291492140832424110245754817565128191393 : Int) * (5250455265279718818937992265813858648019340141471243181270763564463825631426126612329471331876029240643747661882411741958328007521844616691817555033969393664 : Int) = (92446884080280233012018152834195276066608282576566645978233119116290300136298116240698767722318739070670291492140832424110245754817565128191393 : Int) * 1 * 10500910530559437637875984531627717296038680282942486362541527128927651262852253224658942663752058481287495323764823483916656015043689233383635110067938787328 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS004G032082P03LogY * q11EdgeS004G032082P03LogP6) / ((1 : Rat) - (q11EdgeS004G032082P03LogY ^ 2)))) = N3.frac (92446884080280233012018152834195276066608282576566645978233119116290300136298116240698767722318739070670291492140832424110245754817565128191393) (5250455265279718818937992265813858648019340141471243181270763564463825631426126612329471331876029240643747661882411741958328007521844616691817555033969393664) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge60 : (q11EdgeS004G032082P03LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS004G032082P03LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge61 : (q11EdgeS004G032082P03LogK : Rat) = N3.frac (1) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS004G032082P03LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1298307024963 : Int) * 549755813888 - (649153512481 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge70 : (q11EdgeS004G032082P03LogUp - q11EdgeS004G032082P03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1298307024962 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (649153512481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 549755813888 * (1298307024962 : Int) = (1 : Int) * 1099511627776 * (649153512481 : Int) := rfl
  have hBridge76 : ((q11EdgeS004G032082P03LogUp - q11EdgeS004G032082P03LogDown) / q11EdgeS004G032082P03LogDown) = N3.frac (1) (1298307024962) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (944037398568270822000265616289677850616687541558334358902235482353861820704555041559924121950907726743807532329433186783114077118881355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (5250455265279718818937992265813858648019340141471243181270763564463825631426126612329471331876029240643747661882411741958328007521844616691817555033969393664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (2021425277132691745291127022338335579487445954466428624789243972318572868099058745746846462772271257647842849824728520653956282895910177426349758688078216560640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((156894315084302743561519852712469387396846959955093795864417764001246187470715277133352958302272402958857088372871530416445112927273224 : Int) * 5250455265279718818937992265813858648019340141471243181270763564463825631426126612329471331876029240643747661882411741958328007521844616691817555033969393664 - (92446884080280233012018152834195276066608282576566645978233119116290300136298116240698767722318739070670291492140832424110245754817565128191393 : Int) * 944037398568270822000265616289677850616687541558334358902235482353861820704555041559924121950907726743807532329433186783114077118881355) * (2021425277132691745291127022338335579487445954466428624789243972318572868099058745746846462772271257647842849824728520653956282895910177426349758688078216560640 : Int) = (335950815964269548656355335339678001835190230436964213721585111575309939407310509712883724812055604056868613268591809094172954595024164901349017359793366933727 : Int) * 944037398568270822000265616289677850616687541558334358902235482353861820704555041559924121950907726743807532329433186783114077118881355 * 5250455265279718818937992265813858648019340141471243181270763564463825631426126612329471331876029240643747661882411741958328007521844616691817555033969393664 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS004G032082P03LogY * q11EdgeS004G032082P03LogH0)) - ((2 : Rat) * ((q11EdgeS004G032082P03LogY * q11EdgeS004G032082P03LogP6) / ((1 : Rat) - (q11EdgeS004G032082P03LogY ^ 2))))) = N3.frac (335950815964269548656355335339678001835190230436964213721585111575309939407310509712883724812055604056868613268591809094172954595024164901349017359793366933727) (2021425277132691745291127022338335579487445954466428624789243972318572868099058745746846462772271257647842849824728520653956282895910177426349758688078216560640) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS004G032082P03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (2021425277132691745291127022338335579487445954466428624789243972318572868099058745746846462772271257647842849824728520653956282895910177426349758688078216560640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (192778136933583426026451780542214925717110248037951338271068951827866827783494829725918432500102163090500149710152484956164959230032937758097625607307264000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((335950815964269548656355335339678001835190230436964213721585111575309939407310509712883724812055604056868613268591809094172954595024164901349017359793366933727 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 2021425277132691745291127022338335579487445954466428624789243972318572868099058745746846462772271257647842849824728520653956282895910177426349758688078216560640) * (192778136933583426026451780542214925717110248037951338271068951827866827783494829725918432500102163090500149710152484956164959230032937758097625607307264000000000000000000000 : Int) = (165662388565197078703078113916245859901282160386529497423772519566200809197245646238826362835818127044633457057880684816239660610505176918894254626364905044519725413927564463 : Int) * 2021425277132691745291127022338335579487445954466428624789243972318572868099058745746846462772271257647842849824728520653956282895910177426349758688078216560640 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS004G032082P03LogY * q11EdgeS004G032082P03LogH0)) - ((2 : Rat) * ((q11EdgeS004G032082P03LogY * q11EdgeS004G032082P03LogP6) / ((1 : Rat) - (q11EdgeS004G032082P03LogY ^ 2))))) + ((q11EdgeS004G032082P03LogK : Rat) * L2.lo)) = N3.frac (165662388565197078703078113916245859901282160386529497423772519566200809197245646238826362835818127044633457057880684816239660610505176918894254626364905044519725413927564463) (192778136933583426026451780542214925717110248037951338271068951827866827783494829725918432500102163090500149710152484956164959230032937758097625607307264000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (944037398568270822000265616289677850616687541558334358902235482353861820704555041559924121950907726743807532329433186783114077118881355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (5250455265279718818937992265813858648019340141471243181270763564463825631426126612329471331876029240643747661882411741958328007521844616691817555033969393664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2021425277132691745291127022338335579487445954466428624789243972318572868099058745746846462772271257647842849824728520653956282895910177426349758688078216560640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((156894315084302743561519852712469387396846959955093795864417764001246187470715277133352958302272402958857088372871530416445112927273224 : Int) * 5250455265279718818937992265813858648019340141471243181270763564463825631426126612329471331876029240643747661882411741958328007521844616691817555033969393664 + (92446884080280233012018152834195276066608282576566645978233119116290300136298116240698767722318739070670291492140832424110245754817565128191393 : Int) * 944037398568270822000265616289677850616687541558334358902235482353861820704555041559924121950907726743807532329433186783114077118881355) * (2021425277132691745291127022338335579487445954466428624789243972318572868099058745746846462772271257647842849824728520653956282895910177426349758688078216560640 : Int) = (335950815964340732757097151119097255812872560799535502099169067892713178909030053243988674361560942108014798697676225218621903035990729790580226884942074306337 : Int) * 944037398568270822000265616289677850616687541558334358902235482353861820704555041559924121950907726743807532329433186783114077118881355 * 5250455265279718818937992265813858648019340141471243181270763564463825631426126612329471331876029240643747661882411741958328007521844616691817555033969393664 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS004G032082P03LogY * q11EdgeS004G032082P03LogH0)) + ((2 : Rat) * ((q11EdgeS004G032082P03LogY * q11EdgeS004G032082P03LogP6) / ((1 : Rat) - (q11EdgeS004G032082P03LogY ^ 2))))) = N3.frac (335950815964340732757097151119097255812872560799535502099169067892713178909030053243988674361560942108014798697676225218621903035990729790580226884942074306337) (2021425277132691745291127022338335579487445954466428624789243972318572868099058745746846462772271257647842849824728520653956282895910177426349758688078216560640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (2021425277132691745291127022338335579487445954466428624789243972318572868099058745746846462772271257647842849824728520653956282895910177426349758688078216560640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1298307024962 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (2021425277132691745291127022338335579487445954466428624789243972318572868099058745746846462772271257647842849824728520653956282895910177426349758688078216560640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((335950815964340732757097151119097255812872560799535502099169067892713178909030053243988674361560942108014798697676225218621903035990729790580226884942074306337 : Int) * 1298307024962 + (1 : Int) * 2021425277132691745291127022338335579487445954466428624789243972318572868099058745746846462772271257647842849824728520653956282895910177426349758688078216560640) * (2021425277132691745291127022338335579487445954466428624789243972318572868099058745746846462772271257647842849824728520653956282895910177426349758688078216560640 : Int) = (335950815965897702902268981034141932212979102072152812725541043680636978406502291945772640920945951360374733828765514660621280278403735002585148737292474081057 : Int) * 2021425277132691745291127022338335579487445954466428624789243972318572868099058745746846462772271257647842849824728520653956282895910177426349758688078216560640 * 1298307024962 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS004G032082P03LogY * q11EdgeS004G032082P03LogH0)) + ((2 : Rat) * ((q11EdgeS004G032082P03LogY * q11EdgeS004G032082P03LogP6) / ((1 : Rat) - (q11EdgeS004G032082P03LogY ^ 2))))) + ((q11EdgeS004G032082P03LogUp - q11EdgeS004G032082P03LogDown) / q11EdgeS004G032082P03LogDown)) = N3.frac (335950815965897702902268981034141932212979102072152812725541043680636978406502291945772640920945951360374733828765514660621280278403735002585148737292474081057) (2021425277132691745291127022338335579487445954466428624789243972318572868099058745746846462772271257647842849824728520653956282895910177426349758688078216560640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS004G032082P03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (2021425277132691745291127022338335579487445954466428624789243972318572868099058745746846462772271257647842849824728520653956282895910177426349758688078216560640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (192778136933583426026451780542214925717110248037951338271068951827866827783494829725918432500102163090500149710152484956164959230032937758097625607307264000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((335950815965897702902268981034141932212979102072152812725541043680636978406502291945772640920945951360374733828765514660621280278403735002585148737292474081057 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 2021425277132691745291127022338335579487445954466428624789243972318572868099058745746846462772271257647842849824728520653956282895910177426349758688078216560640) * (192778136933583426026451780542214925717110248037951338271068951827866827783494829725918432500102163090500149710152484956164959230032937758097625607307264000000000000000000000 : Int) = (165662388565352351592018455004693108562617151713579414128278762133243490664681580897373524794225472439650410242289442676814017503396517043204756455549915699422789165023152977 : Int) * 2021425277132691745291127022338335579487445954466428624789243972318572868099058745746846462772271257647842849824728520653956282895910177426349758688078216560640 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS004G032082P03LogY * q11EdgeS004G032082P03LogH0)) + ((2 : Rat) * ((q11EdgeS004G032082P03LogY * q11EdgeS004G032082P03LogP6) / ((1 : Rat) - (q11EdgeS004G032082P03LogY ^ 2))))) + ((q11EdgeS004G032082P03LogUp - q11EdgeS004G032082P03LogDown) / q11EdgeS004G032082P03LogDown)) + ((q11EdgeS004G032082P03LogK : Rat) * L2.hi)) = N3.frac (165662388565352351592018455004693108562617151713579414128278762133243490664681580897373524794225472439650410242289442676814017503396517043204756455549915699422789165023152977) (192778136933583426026451780542214925717110248037951338271068951827866827783494829725918432500102163090500149710152484956164959230032937758097625607307264000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (192778136933583426026451780542214925717110248037951338271068951827866827783494829725918432500102163090500149710152484956164959230032937758097625607307264000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (944856742626 : Int) * 192778136933583426026451780542214925717110248037951338271068951827866827783494829725918432500102163090500149710152484956164959230032937758097625607307264000000000000000000000 ≤ (165662388565197078703078113916245859901282160386529497423772519566200809197245646238826362835818127044633457057880684816239660610505176918894254626364905044519725413927564463 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5429086086940137956440754812248721201343950751661027847901558919311970637219755213597073625923874680572633651784901975322398962760548423468945111321774008051784068301324288 rfl
  have hInt114 : (165662388565197078703078113916245859901282160386529497423772519566200809197245646238826362835818127044633457057880684816239660610505176918894254626364905044519725413927564463 : Int) * 1099511627776 < ((944856742626 : Int)+1) * 192778136933583426026451780542214925717110248037951338271068951827866827783494829725918432500102163090500149710152484956164959230032937758097625607307264000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 187349050846643288070011025729966204515766297286290310423167392908554857146275074512321358874178288409927516058367582980842560267272389334628680495985489991948215931698675711 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS004G032082P03LogY * q11EdgeS004G032082P03LogH0)) - ((2 : Rat) * ((q11EdgeS004G032082P03LogY * q11EdgeS004G032082P03LogP6) / ((1 : Rat) - (q11EdgeS004G032082P03LogY ^ 2))))) + ((q11EdgeS004G032082P03LogK : Rat) * L2.lo))) = N3.frac (944856742626) 1099511627776 := root129_rdn_cert (944856742626 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (192778136933583426026451780542214925717110248037951338271068951827866827783494829725918432500102163090500149710152484956164959230032937758097625607307264000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((944856742627 : Int)-1) * 192778136933583426026451780542214925717110248037951338271068951827866827783494829725918432500102163090500149710152484956164959230032937758097625607307264000000000000000000000 < (165662388565352351592018455004693108562617151713579414128278762133243490664681580897373524794225472439650410242289442676814017503396517043204756455549915699422789165023152977 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 176153432955216635867730718745321988432840246528533387090501069647664824052384551367161417376071789585832693082131303562645462137462604282105513743693194464662814469130289151 rfl
  have hInt118 : (165662388565352351592018455004693108562617151713579414128278762133243490664681580897373524794225472439650410242289442676814017503396517043204756455549915699422789165023152977 : Int) * 1099511627776 ≤ (944856742627 : Int) * 192778136933583426026451780542214925717110248037951338271068951827866827783494829725918432500102163090500149710152484956164959230032937758097625607307264000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16624703978366790158721061796892937284270001509417951180567882180202003731110278358757015124030373504667456628021181393519497092570333475992111863614069535337185530869710848 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS004G032082P03LogY * q11EdgeS004G032082P03LogH0)) + ((2 : Rat) * ((q11EdgeS004G032082P03LogY * q11EdgeS004G032082P03LogP6) / ((1 : Rat) - (q11EdgeS004G032082P03LogY ^ 2))))) + ((q11EdgeS004G032082P03LogUp - q11EdgeS004G032082P03LogDown) / q11EdgeS004G032082P03LogDown)) + ((q11EdgeS004G032082P03LogK : Rat) * L2.hi))) = N3.frac (944856742627) 1099511627776 := root129_rup_cert (944856742627 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS004G032082P03LogPositive.lo = N3.frac (472428371313) (549755813888) := rfl
  have hBridge121 : q11EdgeS004G032082P03LogPositive.hi = N3.frac (944856742627) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (944856742626 : Int) * 549755813888 = (472428371313 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS004G032082P03LogY * q11EdgeS004G032082P03LogH0)) - ((2 : Rat) * ((q11EdgeS004G032082P03LogY * q11EdgeS004G032082P03LogP6) / ((1 : Rat) - (q11EdgeS004G032082P03LogY ^ 2))))) + ((q11EdgeS004G032082P03LogK : Rat) * L2.lo))) = q11EdgeS004G032082P03LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (944856742627 : Int) * 1099511627776 = (944856742627 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS004G032082P03LogY * q11EdgeS004G032082P03LogH0)) + ((2 : Rat) * ((q11EdgeS004G032082P03LogY * q11EdgeS004G032082P03LogP6) / ((1 : Rat) - (q11EdgeS004G032082P03LogY ^ 2))))) + ((q11EdgeS004G032082P03LogUp - q11EdgeS004G032082P03LogDown) / q11EdgeS004G032082P03LogDown)) + ((q11EdgeS004G032082P03LogK : Rat) * L2.hi))) = q11EdgeS004G032082P03LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS004G032082P03LogValue : QI := ⟨((472428371313 : Rat) / 549755813888), ((944856742627 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G032082P03LogValue_exact : logI q11EdgeS004G032082P03LogArgument = q11EdgeS004G032082P03LogValue := by
  refine q11LogI082_exact q11EdgeS004G032082P03LogArgument q11EdgeS004G032082P03LogK q11EdgeS004G032082P03LogPositive q11EdgeS004G032082P03LogValue q11EdgeS004G032082P03LogK_exact q11EdgeS004G032082P03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G032082P03LogArgument = N3.frac (24143930566429184568314941183246115380321) (10223518739249849275246363247924626562500) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (10223518739249849275246363247924626562500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10223518739249849275246363247924626562499 rfl
  have hInt7 : (0 : Int) * 10223518739249849275246363247924626562500 < (24143930566429184568314941183246115380321 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24143930566429184568314941183246115380320 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G032082P03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G032082P03LogPositive.lo = N3.frac (472428371313) (549755813888) := rfl
  have hBridge10 : q11EdgeS004G032082P03LogPositive.hi = N3.frac (944856742627) (1099511627776) := rfl
  have hBridge11 : q11EdgeS004G032082P03LogValue.lo = N3.frac (472428371313) (549755813888) := rfl
  have hBridge12 : q11EdgeS004G032082P03LogValue.hi = N3.frac (944856742627) (1099511627776) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (472428371313 : Int) * 549755813888 = (472428371313 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS004G032082P03LogPositive.lo = q11EdgeS004G032082P03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (944856742627 : Int) * 1099511627776 = (944856742627 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS004G032082P03LogPositive.hi = q11EdgeS004G032082P03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G032082P03AtanMagnitude : Rat := ((121352804190836844111 : Rat) / 97043430903125000000)
def q11EdgeS004G032082P03AtanReduced : Rat := ((97043430903125000000 : Rat) / 121352804190836844111)
def q11EdgeS004G032082P03AtanRatio : Rat := ((24115311039989467667 : Rat) / 776541509472722376444)
def q11EdgeS004G032082P03AtanDown : Rat := ((34145070897 : Rat) / 1099511627776)
def q11EdgeS004G032082P03AtanUp : Rat := ((17072535449 : Rat) / 549755813888)
def q11EdgeS004G032082P03AtanIndex : Nat := 3
theorem q11EdgeS004G032082P03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G032082P03AtanArgument = q11EdgeS004G032082P03AtanMagnitude := by
  have hBridge1 : q11EdgeS004G032082P03AtanArgument = N3.frac (121352804190836844111) (97043430903125000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (97043430903125000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 97043430903124999999 rfl
  have hInt5 : (0 : Int) * 97043430903125000000 ≤ (121352804190836844111 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 121352804190836844111 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G032082P03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G032082P03AtanMagnitude = N3.frac (121352804190836844111) (97043430903125000000) := rfl
  have hInt8 : (97043430903125000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (97043430903125000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (121352804190836844111 : Int) * 97043430903125000000 = (121352804190836844111 : Int) * 97043430903125000000 := rfl
  have hBridge11 : q11EdgeS004G032082P03AtanArgument = q11EdgeS004G032082P03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G032082P03AtanReduced_exact : q11AtanPArg082 q11EdgeS004G032082P03AtanMagnitude = q11EdgeS004G032082P03AtanReduced := by
  have hBridge1 : q11EdgeS004G032082P03AtanMagnitude = N3.frac (121352804190836844111) (97043430903125000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (97043430903125000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 97043430903124999999 rfl
  have hInt5 : (1 : Int) * 97043430903125000000 < (121352804190836844111 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24309373287711844110 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G032082P03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (97043430903125000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (121352804190836844111 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (121352804190836844111 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 97043430903125000000 * (121352804190836844111 : Int) = (97043430903125000000 : Int) * 1 * (121352804190836844111 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G032082P03AtanMagnitude) = N3.frac (97043430903125000000) (121352804190836844111) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G032082P03AtanReduced = N3.frac (97043430903125000000) (121352804190836844111) := rfl
  have hInt14 : (121352804190836844111 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (121352804190836844111 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (97043430903125000000 : Int) * 121352804190836844111 = (97043430903125000000 : Int) * 121352804190836844111 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G032082P03AtanMagnitude) = q11EdgeS004G032082P03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G032082P03AtanIndex_exact : atIdx q11EdgeS004G032082P03AtanReduced = q11EdgeS004G032082P03AtanIndex := by
  have hBridge1 : q11EdgeS004G032082P03AtanReduced = N3.frac (97043430903125000000) (121352804190836844111) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (121352804190836844111 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 121352804190836844110 rfl
  have hInt12 : (1 : Int) * 121352804190836844111 ≤ (97043430903125000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 654994643034163155889 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G032082P03AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (121352804190836844111 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 121352804190836844110 rfl
  have hInt24 : (3 : Int) * 121352804190836844111 ≤ (97043430903125000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 412289034652489467667 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS004G032082P03AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt35 : 0 < (121352804190836844111 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 121352804190836844110 rfl
  have hInt36 : (5 : Int) * 121352804190836844111 ≤ (97043430903125000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 169583426270815779445 rfl
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS004G032082P03AtanReduced := by simpa only [hBridge33, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_neg (not_lt_of_ge hBridge37), q11EdgeS004G032082P03AtanIndex]
theorem q11EdgeS004G032082P03AtanRatio_exact : (q11EdgeS004G032082P03AtanReduced - (q11EdgeS004G032082P03AtanIndex : Rat) / 4) / (1 + q11EdgeS004G032082P03AtanReduced * ((q11EdgeS004G032082P03AtanIndex : Rat) / 4)) = q11EdgeS004G032082P03AtanRatio := by
  have hBridge1 : q11EdgeS004G032082P03AtanReduced = N3.frac (97043430903125000000) (121352804190836844111) := rfl
  have hBridge2 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge3 : (q11EdgeS004G032082P03AtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS004G032082P03AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS004G032082P03AtanIndex : Rat) = N3.frac (3) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G032082P03AtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (121352804190836844111 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (485411216763347376444 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((97043430903125000000 : Int) * 4 - (3 : Int) * 121352804190836844111) * (485411216763347376444 : Int) = (24115311039989467667 : Int) * 121352804190836844111 * 4 := rfl
  have hBridge16 : (q11EdgeS004G032082P03AtanReduced - ((q11EdgeS004G032082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (24115311039989467667) (485411216763347376444) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (121352804190836844111 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (40450934730278948037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (97043430903125000000 : Int) * (3 : Int) * (40450934730278948037 : Int) = (24260857725781250000 : Int) * 121352804190836844111 * 4 := rfl
  have hBridge22 : (q11EdgeS004G032082P03AtanReduced * ((q11EdgeS004G032082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (24260857725781250000) (40450934730278948037) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (40450934730278948037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (40450934730278948037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 40450934730278948037 + (24260857725781250000 : Int) * 1) * (40450934730278948037 : Int) = (64711792456060198037 : Int) * 1 * 40450934730278948037 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G032082P03AtanReduced * ((q11EdgeS004G032082P03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (64711792456060198037) (40450934730278948037) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (485411216763347376444 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (40450934730278948037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (776541509472722376444 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (64711792456060198037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (24115311039989467667 : Int) * 40450934730278948037 * (776541509472722376444 : Int) = (24115311039989467667 : Int) * 485411216763347376444 * (64711792456060198037 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G032082P03AtanReduced - ((q11EdgeS004G032082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G032082P03AtanReduced * ((q11EdgeS004G032082P03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (24115311039989467667) (776541509472722376444) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G032082P03AtanRatio = N3.frac (24115311039989467667) (776541509472722376444) := rfl
  have hInt35 : (776541509472722376444 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (776541509472722376444 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (24115311039989467667 : Int) * 776541509472722376444 = (24115311039989467667 : Int) * 776541509472722376444 := rfl
  have hBridge38 : ((q11EdgeS004G032082P03AtanReduced - ((q11EdgeS004G032082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G032082P03AtanReduced * ((q11EdgeS004G032082P03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G032082P03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G032082P03AtanDown_exact : rdn q11EdgeS004G032082P03AtanRatio = q11EdgeS004G032082P03AtanDown := by
  have hBridge1 : q11EdgeS004G032082P03AtanRatio = N3.frac (24115311039989467667) (776541509472722376444) := rfl
  have hInt2 : 0 < (776541509472722376444 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (34145070897 : Int) * 776541509472722376444 ≤ (24115311039989467667 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 493860393160188368324 rfl
  have hInt4 : (24115311039989467667 : Int) * 1099511627776 < ((34145070897 : Int)+1) * 776541509472722376444 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 282681116312534008119 rfl
  have hBridge5 : (rdn q11EdgeS004G032082P03AtanRatio) = N3.frac (34145070897) 1099511627776 := root129_rdn_cert (34145070897 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G032082P03AtanDown = N3.frac (34145070897) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (34145070897 : Int) * 1099511627776 = (34145070897 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G032082P03AtanRatio) = q11EdgeS004G032082P03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G032082P03AtanUp_exact : rup q11EdgeS004G032082P03AtanRatio = q11EdgeS004G032082P03AtanUp := by
  have hBridge1 : q11EdgeS004G032082P03AtanRatio = N3.frac (24115311039989467667) (776541509472722376444) := rfl
  have hInt2 : 0 < (776541509472722376444 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((34145070898 : Int)-1) * 776541509472722376444 < (24115311039989467667 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 493860393160188368323 rfl
  have hInt4 : (24115311039989467667 : Int) * 1099511627776 ≤ (34145070898 : Int) * 776541509472722376444 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 282681116312534008120 rfl
  have hBridge5 : (rup q11EdgeS004G032082P03AtanRatio) = N3.frac (34145070898) 1099511627776 := root129_rup_cert (34145070898 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G032082P03AtanUp = N3.frac (17072535449) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (34145070898 : Int) * 549755813888 = (17072535449 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G032082P03AtanRatio) = q11EdgeS004G032082P03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G032082P03AtanH0 : Rat := ((141978113881392568505334154737446673359536189791840879698249603218837410242841736378429020812334989529136023476780920553371 : Rat) / (55 * 2 ^ 400))
def q11EdgeS004G032082P03AtanH1 : Rat := ((117411355680956205500678409121493931065018279507867189178920871352641151971258111350049352919605903 : Rat) / (165 * 2 ^ 320))
def q11EdgeS004G032082P03AtanH2 : Rat := ((19421939614671451553273133984578409967400876800622641005689146688265237851 : Rat) / (55 * 2 ^ 240))
def q11EdgeS004G032082P03AtanH3 : Rat := ((16064468730828427254248849442433625140893913588551 : Rat) / (77 * 2 ^ 160))
def q11EdgeS004G032082P03AtanH4 : Rat := ((13287691042961870514306455 : Rat) / (99 * 2 ^ 80))
def q11EdgeS004G032082P03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G032082P03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G032082P03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G032082P03AtanP1 : Rat := ((1165885866561156384609 : Rat) / (1 * 2 ^ 80))
def q11EdgeS004G032082P03AtanP2 : Rat := ((1359289853847058551177482560775443932082881 : Rat) / (1 * 2 ^ 160))
def q11EdgeS004G032082P03AtanP3 : Rat := ((1584776829160265470512775961677469793985790130894562444900778529 : Rat) / (1 * 2 ^ 240))
def q11EdgeS004G032082P03AtanP4 : Rat := ((1847668906771557796742374683015929339449296602976130332537246995914879761063053260161 : Rat) / (1 * 2 ^ 320))
def q11EdgeS004G032082P03AtanP5 : Rat := ((2154171064489462129702426337695338924629122437533260690873246758019900494570511049852019522384757453262049 : Rat) / (1 * 2 ^ 400))
def q11EdgeS004G032082P03AtanP6 : Rat := ((2511517598243265249340545206107973662980990066159284837621079606183252847158146210626409967664903568235095961621331710307403841 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS004G032082P03AtanH6_exact : hsum (-q11EdgeS004G032082P03AtanDown ^ 2) 6 0 = q11EdgeS004G032082P03AtanH6 := by
  have hBridge1 : q11EdgeS004G032082P03AtanDown = N3.frac (34145070897) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (34145070897 : Int) * (34145070897 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1165885866561156384609 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G032082P03AtanDown * q11EdgeS004G032082P03AtanDown) = N3.frac (1165885866561156384609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G032082P03AtanDown ^ 2) = (q11EdgeS004G032082P03AtanDown * q11EdgeS004G032082P03AtanDown) := pow_two q11EdgeS004G032082P03AtanDown
  have hBridge8 : (q11EdgeS004G032082P03AtanDown ^ 2) = N3.frac (1165885866561156384609) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G032082P03AtanDown ^ 2)) = N3.frac (-1165885866561156384609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1165885866561156384609) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G032082P03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G032082P03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G032082P03AtanH5_exact : hsum (-q11EdgeS004G032082P03AtanDown ^ 2) 5 1 = q11EdgeS004G032082P03AtanH5 := by
  have hBridge1 : q11EdgeS004G032082P03AtanDown = N3.frac (34145070897) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (34145070897 : Int) * (34145070897 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1165885866561156384609 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G032082P03AtanDown * q11EdgeS004G032082P03AtanDown) = N3.frac (1165885866561156384609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G032082P03AtanDown ^ 2) = (q11EdgeS004G032082P03AtanDown * q11EdgeS004G032082P03AtanDown) := pow_two q11EdgeS004G032082P03AtanDown
  have hBridge8 : (q11EdgeS004G032082P03AtanDown ^ 2) = N3.frac (1165885866561156384609) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G032082P03AtanDown ^ 2)) = N3.frac (-1165885866561156384609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1165885866561156384609) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G032082P03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G032082P03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1165885866561156384609 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G032082P03AtanDown ^ 2)) * q11EdgeS004G032082P03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G032082P03AtanDown ^ 2)) * q11EdgeS004G032082P03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G032082P03AtanDown ^ 2)) * q11EdgeS004G032082P03AtanH6)) = q11EdgeS004G032082P03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G032082P03AtanDown ^ 2) 5 0 q11EdgeS004G032082P03AtanH6 q11EdgeS004G032082P03AtanH5 q11EdgeS004G032082P03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_a32748be52e71745 : q11EdgeS004G032082P03AtanH4 = N3.frac (13287691042961870514306455) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G032082P03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G032082P03AtanH4_exact : hsum (-q11EdgeS004G032082P03AtanDown ^ 2) 4 2 = q11EdgeS004G032082P03AtanH4 := by
  have hBridge1 : q11EdgeS004G032082P03AtanDown = N3.frac (34145070897) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (34145070897 : Int) * (34145070897 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1165885866561156384609 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G032082P03AtanDown * q11EdgeS004G032082P03AtanDown) = N3.frac (1165885866561156384609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G032082P03AtanDown ^ 2) = (q11EdgeS004G032082P03AtanDown * q11EdgeS004G032082P03AtanDown) := pow_two q11EdgeS004G032082P03AtanDown
  have hBridge8 : (q11EdgeS004G032082P03AtanDown ^ 2) = N3.frac (1165885866561156384609) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G032082P03AtanDown ^ 2)) = N3.frac (-1165885866561156384609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1165885866561156384609) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G032082P03AtanH4 = N3.frac (13287691042961870514306455) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_a32748be52e71745
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G032082P03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1165885866561156384609 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-1165885866561156384609 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G032082P03AtanDown ^ 2)) * q11EdgeS004G032082P03AtanH5) = N3.frac (-1165885866561156384609) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-1165885866561156384609 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13287691042961870514306455 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G032082P03AtanDown ^ 2)) * q11EdgeS004G032082P03AtanH5)) = N3.frac (13287691042961870514306455) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13287691042961870514306455 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13287691042961870514306455 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G032082P03AtanDown ^ 2)) * q11EdgeS004G032082P03AtanH5)) = q11EdgeS004G032082P03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G032082P03AtanDown ^ 2) 4 1 q11EdgeS004G032082P03AtanH5 q11EdgeS004G032082P03AtanH4 q11EdgeS004G032082P03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_4cabea9944792897 : q11EdgeS004G032082P03AtanH3 = N3.frac (16064468730828427254248849442433625140893913588551) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G032082P03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G032082P03AtanH3_exact : hsum (-q11EdgeS004G032082P03AtanDown ^ 2) 3 3 = q11EdgeS004G032082P03AtanH3 := by
  have hBridge1 : q11EdgeS004G032082P03AtanDown = N3.frac (34145070897) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (34145070897 : Int) * (34145070897 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1165885866561156384609 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G032082P03AtanDown * q11EdgeS004G032082P03AtanDown) = N3.frac (1165885866561156384609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G032082P03AtanDown ^ 2) = (q11EdgeS004G032082P03AtanDown * q11EdgeS004G032082P03AtanDown) := pow_two q11EdgeS004G032082P03AtanDown
  have hBridge8 : (q11EdgeS004G032082P03AtanDown ^ 2) = N3.frac (1165885866561156384609) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G032082P03AtanDown ^ 2)) = N3.frac (-1165885866561156384609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1165885866561156384609) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G032082P03AtanH3 = N3.frac (16064468730828427254248849442433625140893913588551) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_4cabea9944792897
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G032082P03AtanH4 = N3.frac (13287691042961870514306455) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_a32748be52e71745
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1165885866561156384609 : Int) * (13287691042961870514306455 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-1721325687357835141669102492212582188763483455 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G032082P03AtanDown ^ 2)) * q11EdgeS004G032082P03AtanH4) = N3.frac (-1721325687357835141669102492212582188763483455) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-1721325687357835141669102492212582188763483455 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16064468730828427254248849442433625140893913588551 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G032082P03AtanDown ^ 2)) * q11EdgeS004G032082P03AtanH4)) = N3.frac (16064468730828427254248849442433625140893913588551) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16064468730828427254248849442433625140893913588551 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16064468730828427254248849442433625140893913588551 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G032082P03AtanDown ^ 2)) * q11EdgeS004G032082P03AtanH4)) = q11EdgeS004G032082P03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G032082P03AtanDown ^ 2) 3 2 q11EdgeS004G032082P03AtanH4 q11EdgeS004G032082P03AtanH3 q11EdgeS004G032082P03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_03bae93d42ad5625 : q11EdgeS004G032082P03AtanH2 = N3.frac (19421939614671451553273133984578409967400876800622641005689146688265237851) (((55 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G032082P03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G032082P03AtanH2_exact : hsum (-q11EdgeS004G032082P03AtanDown ^ 2) 2 4 = q11EdgeS004G032082P03AtanH2 := by
  have hBridge1 : q11EdgeS004G032082P03AtanDown = N3.frac (34145070897) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (34145070897 : Int) * (34145070897 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1165885866561156384609 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G032082P03AtanDown * q11EdgeS004G032082P03AtanDown) = N3.frac (1165885866561156384609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G032082P03AtanDown ^ 2) = (q11EdgeS004G032082P03AtanDown * q11EdgeS004G032082P03AtanDown) := pow_two q11EdgeS004G032082P03AtanDown
  have hBridge8 : (q11EdgeS004G032082P03AtanDown ^ 2) = N3.frac (1165885866561156384609) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G032082P03AtanDown ^ 2)) = N3.frac (-1165885866561156384609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1165885866561156384609) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G032082P03AtanH2 = N3.frac (19421939614671451553273133984578409967400876800622641005689146688265237851) (((55 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_03bae93d42ad5625
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G032082P03AtanH3 = N3.frac (16064468730828427254248849442433625140893913588551) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_4cabea9944792897
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((11 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1165885866561156384609 : Int) * (16064468730828427254248849442433625140893913588551 : Int) * (((11 * 2 ^ 240 : Nat) : Int) : Int) = (-2675619578155214428627704718738741340289213001833506729704305190715937 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G032082P03AtanDown ^ 2)) * q11EdgeS004G032082P03AtanH3) = N3.frac (-2675619578155214428627704718738741340289213001833506729704305190715937) (((11 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((55 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 240 : Nat) : Int) + (-2675619578155214428627704718738741340289213001833506729704305190715937 : Int) * 5) * (((55 * 2 ^ 240 : Nat) : Int) : Int) = (19421939614671451553273133984578409967400876800622641005689146688265237851 : Int) * 5 * ((11 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G032082P03AtanDown ^ 2)) * q11EdgeS004G032082P03AtanH3)) = N3.frac (19421939614671451553273133984578409967400876800622641005689146688265237851) (((55 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((55 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt31 : (((55 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt32 : (19421939614671451553273133984578409967400876800622641005689146688265237851 : Int) * ((55 * 2 ^ 240 : Nat) : Int) = (19421939614671451553273133984578409967400876800622641005689146688265237851 : Int) * ((55 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G032082P03AtanDown ^ 2)) * q11EdgeS004G032082P03AtanH3)) = q11EdgeS004G032082P03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G032082P03AtanDown ^ 2) 2 3 q11EdgeS004G032082P03AtanH3 q11EdgeS004G032082P03AtanH2 q11EdgeS004G032082P03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_5eaab325ef815c78 : q11EdgeS004G032082P03AtanH1 = N3.frac (117411355680956205500678409121493931065018279507867189178920871352641151971258111350049352919605903) (((165 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G032082P03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G032082P03AtanH1_exact : hsum (-q11EdgeS004G032082P03AtanDown ^ 2) 1 5 = q11EdgeS004G032082P03AtanH1 := by
  have hBridge1 : q11EdgeS004G032082P03AtanDown = N3.frac (34145070897) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (34145070897 : Int) * (34145070897 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1165885866561156384609 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G032082P03AtanDown * q11EdgeS004G032082P03AtanDown) = N3.frac (1165885866561156384609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G032082P03AtanDown ^ 2) = (q11EdgeS004G032082P03AtanDown * q11EdgeS004G032082P03AtanDown) := pow_two q11EdgeS004G032082P03AtanDown
  have hBridge8 : (q11EdgeS004G032082P03AtanDown ^ 2) = N3.frac (1165885866561156384609) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G032082P03AtanDown ^ 2)) = N3.frac (-1165885866561156384609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1165885866561156384609) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G032082P03AtanH1 = N3.frac (117411355680956205500678409121493931065018279507867189178920871352641151971258111350049352919605903) (((165 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_5eaab325ef815c78
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G032082P03AtanH2 = N3.frac (19421939614671451553273133984578409967400876800622641005689146688265237851) (((55 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_03bae93d42ad5625
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((55 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt22 : (((55 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt23 : (-1165885866561156384609 : Int) * (19421939614671451553273133984578409967400876800622641005689146688265237851 : Int) * (((55 * 2 ^ 320 : Nat) : Int) : Int) = (-22643764897949677015928239277145079376823073916237722722139025860310982225706300404520620635259 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((55 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G032082P03AtanDown ^ 2)) * q11EdgeS004G032082P03AtanH2) = N3.frac (-22643764897949677015928239277145079376823073916237722722139025860310982225706300404520620635259) (((55 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((55 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt27 : (((165 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt28 : ((1 : Int) * ((55 * 2 ^ 320 : Nat) : Int) + (-22643764897949677015928239277145079376823073916237722722139025860310982225706300404520620635259 : Int) * 3) * (((165 * 2 ^ 320 : Nat) : Int) : Int) = (117411355680956205500678409121493931065018279507867189178920871352641151971258111350049352919605903 : Int) * 3 * ((55 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G032082P03AtanDown ^ 2)) * q11EdgeS004G032082P03AtanH2)) = N3.frac (117411355680956205500678409121493931065018279507867189178920871352641151971258111350049352919605903) (((165 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((165 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt31 : (((165 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt32 : (117411355680956205500678409121493931065018279507867189178920871352641151971258111350049352919605903 : Int) * ((165 * 2 ^ 320 : Nat) : Int) = (117411355680956205500678409121493931065018279507867189178920871352641151971258111350049352919605903 : Int) * ((165 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G032082P03AtanDown ^ 2)) * q11EdgeS004G032082P03AtanH2)) = q11EdgeS004G032082P03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G032082P03AtanDown ^ 2) 1 4 q11EdgeS004G032082P03AtanH2 q11EdgeS004G032082P03AtanH1 q11EdgeS004G032082P03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_0c71d2add60faa57 : q11EdgeS004G032082P03AtanH0 = N3.frac (141978113881392568505334154737446673359536189791840879698249603218837410242841736378429020812334989529136023476780920553371) (((55 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G032082P03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G032082P03AtanH0_exact : hsum (-q11EdgeS004G032082P03AtanDown ^ 2) 0 6 = q11EdgeS004G032082P03AtanH0 := by
  have hBridge1 : q11EdgeS004G032082P03AtanDown = N3.frac (34145070897) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (34145070897 : Int) * (34145070897 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1165885866561156384609 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G032082P03AtanDown * q11EdgeS004G032082P03AtanDown) = N3.frac (1165885866561156384609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G032082P03AtanDown ^ 2) = (q11EdgeS004G032082P03AtanDown * q11EdgeS004G032082P03AtanDown) := pow_two q11EdgeS004G032082P03AtanDown
  have hBridge8 : (q11EdgeS004G032082P03AtanDown ^ 2) = N3.frac (1165885866561156384609) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G032082P03AtanDown ^ 2)) = N3.frac (-1165885866561156384609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1165885866561156384609) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G032082P03AtanH0 = N3.frac (141978113881392568505334154737446673359536189791840879698249603218837410242841736378429020812334989529136023476780920553371) (((55 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_0c71d2add60faa57
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G032082P03AtanH1 = N3.frac (117411355680956205500678409121493931065018279507867189178920871352641151971258111350049352919605903) (((165 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_5eaab325ef815c78
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((165 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt22 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt23 : (-1165885866561156384609 : Int) * (117411355680956205500678409121493931065018279507867189178920871352641151971258111350049352919605903 : Int) * (((55 * 2 ^ 400 : Nat) : Int) : Int) = (-45629413387403925741399722718979728597628813766413507436661390898208968084529326201473618072591199838650981720191582309 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((165 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G032082P03AtanDown ^ 2)) * q11EdgeS004G032082P03AtanH1) = N3.frac (-45629413387403925741399722718979728597628813766413507436661390898208968084529326201473618072591199838650981720191582309) (((55 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt27 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt28 : ((1 : Int) * ((55 * 2 ^ 400 : Nat) : Int) + (-45629413387403925741399722718979728597628813766413507436661390898208968084529326201473618072591199838650981720191582309 : Int) * 1) * (((55 * 2 ^ 400 : Nat) : Int) : Int) = (141978113881392568505334154737446673359536189791840879698249603218837410242841736378429020812334989529136023476780920553371 : Int) * 1 * ((55 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G032082P03AtanDown ^ 2)) * q11EdgeS004G032082P03AtanH1)) = N3.frac (141978113881392568505334154737446673359536189791840879698249603218837410242841736378429020812334989529136023476780920553371) (((55 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt31 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt32 : (141978113881392568505334154737446673359536189791840879698249603218837410242841736378429020812334989529136023476780920553371 : Int) * ((55 * 2 ^ 400 : Nat) : Int) = (141978113881392568505334154737446673359536189791840879698249603218837410242841736378429020812334989529136023476780920553371 : Int) * ((55 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G032082P03AtanDown ^ 2)) * q11EdgeS004G032082P03AtanH1)) = q11EdgeS004G032082P03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G032082P03AtanDown ^ 2) 0 5 q11EdgeS004G032082P03AtanH1 q11EdgeS004G032082P03AtanH0 q11EdgeS004G032082P03AtanH1_exact hBridge33
theorem q11EdgeS004G032082P03AtanP0_exact : (q11EdgeS004G032082P03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G032082P03AtanP0 := by
  have hBridge1 : q11EdgeS004G032082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G032082P03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_c7ceadf0a1841caa : q11EdgeS004G032082P03AtanP1 = N3.frac (1165885866561156384609) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G032082P03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G032082P03AtanP1_exact : (q11EdgeS004G032082P03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G032082P03AtanP1 := by
  have hBridge1 : q11EdgeS004G032082P03AtanP1 = N3.frac (1165885866561156384609) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_c7ceadf0a1841caa
  have hBridge2 : q11EdgeS004G032082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G032082P03AtanDown = N3.frac (34145070897) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (34145070897 : Int) * (34145070897 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1165885866561156384609 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G032082P03AtanDown * q11EdgeS004G032082P03AtanDown) = N3.frac (1165885866561156384609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G032082P03AtanDown ^ 2) = (q11EdgeS004G032082P03AtanDown * q11EdgeS004G032082P03AtanDown) := pow_two q11EdgeS004G032082P03AtanDown
  have hBridge10 : (q11EdgeS004G032082P03AtanDown ^ 2) = N3.frac (1165885866561156384609) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1165885866561156384609 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1165885866561156384609 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G032082P03AtanP0 * (q11EdgeS004G032082P03AtanDown ^ 2)) = N3.frac (1165885866561156384609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1165885866561156384609 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (1165885866561156384609 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G032082P03AtanP0 * (q11EdgeS004G032082P03AtanDown ^ 2)) = q11EdgeS004G032082P03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G032082P03AtanDown ^ 2) 0 q11EdgeS004G032082P03AtanP0 q11EdgeS004G032082P03AtanP1 q11EdgeS004G032082P03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_9a93277e5196f326 : q11EdgeS004G032082P03AtanP2 = N3.frac (1359289853847058551177482560775443932082881) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G032082P03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G032082P03AtanP2_exact : (q11EdgeS004G032082P03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G032082P03AtanP2 := by
  have hBridge1 : q11EdgeS004G032082P03AtanP2 = N3.frac (1359289853847058551177482560775443932082881) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_9a93277e5196f326
  have hBridge2 : q11EdgeS004G032082P03AtanP1 = N3.frac (1165885866561156384609) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_c7ceadf0a1841caa
  have hBridge3 : q11EdgeS004G032082P03AtanDown = N3.frac (34145070897) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (34145070897 : Int) * (34145070897 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1165885866561156384609 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G032082P03AtanDown * q11EdgeS004G032082P03AtanDown) = N3.frac (1165885866561156384609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G032082P03AtanDown ^ 2) = (q11EdgeS004G032082P03AtanDown * q11EdgeS004G032082P03AtanDown) := pow_two q11EdgeS004G032082P03AtanDown
  have hBridge10 : (q11EdgeS004G032082P03AtanDown ^ 2) = N3.frac (1165885866561156384609) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1165885866561156384609 : Int) * (1165885866561156384609 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (1359289853847058551177482560775443932082881 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G032082P03AtanP1 * (q11EdgeS004G032082P03AtanDown ^ 2)) = N3.frac (1359289853847058551177482560775443932082881) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1359289853847058551177482560775443932082881 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (1359289853847058551177482560775443932082881 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G032082P03AtanP1 * (q11EdgeS004G032082P03AtanDown ^ 2)) = q11EdgeS004G032082P03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G032082P03AtanDown ^ 2) 1 q11EdgeS004G032082P03AtanP1 q11EdgeS004G032082P03AtanP2 q11EdgeS004G032082P03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_3f17bf084d237c19 : q11EdgeS004G032082P03AtanP3 = N3.frac (1584776829160265470512775961677469793985790130894562444900778529) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G032082P03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G032082P03AtanP3_exact : (q11EdgeS004G032082P03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G032082P03AtanP3 := by
  have hBridge1 : q11EdgeS004G032082P03AtanP3 = N3.frac (1584776829160265470512775961677469793985790130894562444900778529) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_3f17bf084d237c19
  have hBridge2 : q11EdgeS004G032082P03AtanP2 = N3.frac (1359289853847058551177482560775443932082881) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_9a93277e5196f326
  have hBridge3 : q11EdgeS004G032082P03AtanDown = N3.frac (34145070897) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (34145070897 : Int) * (34145070897 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1165885866561156384609 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G032082P03AtanDown * q11EdgeS004G032082P03AtanDown) = N3.frac (1165885866561156384609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G032082P03AtanDown ^ 2) = (q11EdgeS004G032082P03AtanDown * q11EdgeS004G032082P03AtanDown) := pow_two q11EdgeS004G032082P03AtanDown
  have hBridge10 : (q11EdgeS004G032082P03AtanDown ^ 2) = N3.frac (1165885866561156384609) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1359289853847058551177482560775443932082881 : Int) * (1165885866561156384609 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (1584776829160265470512775961677469793985790130894562444900778529 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G032082P03AtanP2 * (q11EdgeS004G032082P03AtanDown ^ 2)) = N3.frac (1584776829160265470512775961677469793985790130894562444900778529) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1584776829160265470512775961677469793985790130894562444900778529 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (1584776829160265470512775961677469793985790130894562444900778529 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G032082P03AtanP2 * (q11EdgeS004G032082P03AtanDown ^ 2)) = q11EdgeS004G032082P03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G032082P03AtanDown ^ 2) 2 q11EdgeS004G032082P03AtanP2 q11EdgeS004G032082P03AtanP3 q11EdgeS004G032082P03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_a28c325c1bfcdc9b : q11EdgeS004G032082P03AtanP4 = N3.frac (1847668906771557796742374683015929339449296602976130332537246995914879761063053260161) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G032082P03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G032082P03AtanP4_exact : (q11EdgeS004G032082P03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G032082P03AtanP4 := by
  have hBridge1 : q11EdgeS004G032082P03AtanP4 = N3.frac (1847668906771557796742374683015929339449296602976130332537246995914879761063053260161) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_a28c325c1bfcdc9b
  have hBridge2 : q11EdgeS004G032082P03AtanP3 = N3.frac (1584776829160265470512775961677469793985790130894562444900778529) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_3f17bf084d237c19
  have hBridge3 : q11EdgeS004G032082P03AtanDown = N3.frac (34145070897) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (34145070897 : Int) * (34145070897 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1165885866561156384609 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G032082P03AtanDown * q11EdgeS004G032082P03AtanDown) = N3.frac (1165885866561156384609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G032082P03AtanDown ^ 2) = (q11EdgeS004G032082P03AtanDown * q11EdgeS004G032082P03AtanDown) := pow_two q11EdgeS004G032082P03AtanDown
  have hBridge10 : (q11EdgeS004G032082P03AtanDown ^ 2) = N3.frac (1165885866561156384609) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1584776829160265470512775961677469793985790130894562444900778529 : Int) * (1165885866561156384609 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (1847668906771557796742374683015929339449296602976130332537246995914879761063053260161 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G032082P03AtanP3 * (q11EdgeS004G032082P03AtanDown ^ 2)) = N3.frac (1847668906771557796742374683015929339449296602976130332537246995914879761063053260161) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1847668906771557796742374683015929339449296602976130332537246995914879761063053260161 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (1847668906771557796742374683015929339449296602976130332537246995914879761063053260161 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G032082P03AtanP3 * (q11EdgeS004G032082P03AtanDown ^ 2)) = q11EdgeS004G032082P03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G032082P03AtanDown ^ 2) 3 q11EdgeS004G032082P03AtanP3 q11EdgeS004G032082P03AtanP4 q11EdgeS004G032082P03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_b6108c41d4c4152c : q11EdgeS004G032082P03AtanP5 = N3.frac (2154171064489462129702426337695338924629122437533260690873246758019900494570511049852019522384757453262049) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G032082P03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G032082P03AtanP5_exact : (q11EdgeS004G032082P03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G032082P03AtanP5 := by
  have hBridge1 : q11EdgeS004G032082P03AtanP5 = N3.frac (2154171064489462129702426337695338924629122437533260690873246758019900494570511049852019522384757453262049) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_b6108c41d4c4152c
  have hBridge2 : q11EdgeS004G032082P03AtanP4 = N3.frac (1847668906771557796742374683015929339449296602976130332537246995914879761063053260161) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_a28c325c1bfcdc9b
  have hBridge3 : q11EdgeS004G032082P03AtanDown = N3.frac (34145070897) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (34145070897 : Int) * (34145070897 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1165885866561156384609 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G032082P03AtanDown * q11EdgeS004G032082P03AtanDown) = N3.frac (1165885866561156384609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G032082P03AtanDown ^ 2) = (q11EdgeS004G032082P03AtanDown * q11EdgeS004G032082P03AtanDown) := pow_two q11EdgeS004G032082P03AtanDown
  have hBridge10 : (q11EdgeS004G032082P03AtanDown ^ 2) = N3.frac (1165885866561156384609) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1847668906771557796742374683015929339449296602976130332537246995914879761063053260161 : Int) * (1165885866561156384609 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (2154171064489462129702426337695338924629122437533260690873246758019900494570511049852019522384757453262049 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G032082P03AtanP4 * (q11EdgeS004G032082P03AtanDown ^ 2)) = N3.frac (2154171064489462129702426337695338924629122437533260690873246758019900494570511049852019522384757453262049) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2154171064489462129702426337695338924629122437533260690873246758019900494570511049852019522384757453262049 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (2154171064489462129702426337695338924629122437533260690873246758019900494570511049852019522384757453262049 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G032082P03AtanP4 * (q11EdgeS004G032082P03AtanDown ^ 2)) = q11EdgeS004G032082P03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G032082P03AtanDown ^ 2) 4 q11EdgeS004G032082P03AtanP4 q11EdgeS004G032082P03AtanP5 q11EdgeS004G032082P03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_790a5730a77729a8 : q11EdgeS004G032082P03AtanP6 = N3.frac (2511517598243265249340545206107973662980990066159284837621079606183252847158146210626409967664903568235095961621331710307403841) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS004G032082P03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G032082P03AtanP6_exact : (q11EdgeS004G032082P03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G032082P03AtanP6 := by
  have hBridge1 : q11EdgeS004G032082P03AtanP6 = N3.frac (2511517598243265249340545206107973662980990066159284837621079606183252847158146210626409967664903568235095961621331710307403841) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_790a5730a77729a8
  have hBridge2 : q11EdgeS004G032082P03AtanP5 = N3.frac (2154171064489462129702426337695338924629122437533260690873246758019900494570511049852019522384757453262049) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_b6108c41d4c4152c
  have hBridge3 : q11EdgeS004G032082P03AtanDown = N3.frac (34145070897) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (34145070897 : Int) * (34145070897 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1165885866561156384609 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G032082P03AtanDown * q11EdgeS004G032082P03AtanDown) = N3.frac (1165885866561156384609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G032082P03AtanDown ^ 2) = (q11EdgeS004G032082P03AtanDown * q11EdgeS004G032082P03AtanDown) := pow_two q11EdgeS004G032082P03AtanDown
  have hBridge10 : (q11EdgeS004G032082P03AtanDown ^ 2) = N3.frac (1165885866561156384609) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2154171064489462129702426337695338924629122437533260690873246758019900494570511049852019522384757453262049 : Int) * (1165885866561156384609 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (2511517598243265249340545206107973662980990066159284837621079606183252847158146210626409967664903568235095961621331710307403841 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G032082P03AtanP5 * (q11EdgeS004G032082P03AtanDown ^ 2)) = N3.frac (2511517598243265249340545206107973662980990066159284837621079606183252847158146210626409967664903568235095961621331710307403841) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2511517598243265249340545206107973662980990066159284837621079606183252847158146210626409967664903568235095961621331710307403841 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (2511517598243265249340545206107973662980990066159284837621079606183252847158146210626409967664903568235095961621331710307403841 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G032082P03AtanP5 * (q11EdgeS004G032082P03AtanDown ^ 2)) = q11EdgeS004G032082P03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G032082P03AtanDown ^ 2) 5 q11EdgeS004G032082P03AtanP5 q11EdgeS004G032082P03AtanP6 q11EdgeS004G032082P03AtanP5_exact hBridge19
def q11EdgeS004G032082P03AtanSeries : QI := ⟨((76189026893920620459833414983147670699749798938149561468067082500464566938718586807538911540655692537961418018400612064631645137283071229026331638191622324921 : Rat) / (715 * 2 ^ 520)), ((76189026896152670682742503538204252724117935688270735337616952792277629305143506158023924843473832208274187721695505406749570037700780386397085441830682492231 : Rat) / (715 * 2 ^ 520))⟩
def q11EdgeS004G032082P03AtanShifted : QI := ⟨((157875731541242085440128496360189959882632897704880586905409004217184455912859178748897522333571112154304532886653431972708578677596901911242196887315260713918048177655327593 : Rat) / (68187713623046875 * 2 ^ 520)), ((157875731541454950337414268084752917169226732227680343140982171389770352791128702373045304181609099072653473237646718424574948719610085844893074354885466294388418967670936727 : Rat) / (68187713623046875 * 2 ^ 520))⟩
def q11EdgeS004G032082P03AtanPositive : QI := ⟨((209765109386489445376442376801999439289970614025207380000093738557414046481644339731853202924738319204912825587716029105746149938480899796489525200330643930111341662998047593 : Rat) / (68187713623046875 * 2 ^ 520)), ((209765109386702310274898385668885267295094163864623002932584355261460339022154140020095352604990977276632534996715826293793961970069686455526197837116003538598277401626858647 : Rat) / (68187713623046875 * 2 ^ 520))⟩
def q11EdgeS004G032082P03AtanValue : QI := ⟨((492718886905 : Rat) / 549755813888), ((246359443453 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_49f9f5d6c418bcef : q11EdgeS004G032082P03AtanSeries.lo = N3.frac (76189026893920620459833414983147670699749798938149561468067082500464566938718586807538911540655692537961418018400612064631645137283071229026331638191622324921) (((715 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G032082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_348c2a0c3054899b : q11EdgeS004G032082P03AtanSeries.hi = N3.frac (76189026896152670682742503538204252724117935688270735337616952792277629305143506158023924843473832208274187721695505406749570037700780386397085441830682492231) (((715 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G032082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G032082P03AtanSeries_exact : atser q11EdgeS004G032082P03AtanRatio = q11EdgeS004G032082P03AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G032082P03AtanRatio q11EdgeS004G032082P03AtanDown q11EdgeS004G032082P03AtanUp q11EdgeS004G032082P03AtanH0 q11EdgeS004G032082P03AtanP6 q11EdgeS004G032082P03AtanSeries
    q11EdgeS004G032082P03AtanDown_exact q11EdgeS004G032082P03AtanUp_exact q11EdgeS004G032082P03AtanH0_exact q11EdgeS004G032082P03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G032082P03AtanDown = N3.frac (34145070897) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G032082P03AtanUp = N3.frac (17072535449) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G032082P03AtanH0 = N3.frac (141978113881392568505334154737446673359536189791840879698249603218837410242841736378429020812334989529136023476780920553371) (((55 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_0c71d2add60faa57
  have hBridge7 : q11EdgeS004G032082P03AtanP6 = N3.frac (2511517598243265249340545206107973662980990066159284837621079606183252847158146210626409967664903568235095961621331710307403841) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_790a5730a77729a8
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (34145070897 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34145070897 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS004G032082P03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt14 : (((55 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt15 : (34145070897 : Int) * (141978113881392568505334154737446673359536189791840879698249603218837410242841736378429020812334989529136023476780920553371 : Int) * (((55 * 2 ^ 440 : Nat) : Int) : Int) = (4847852764302489100703564036185685082618164371479654509439580668709322778657705075392042937119466749586102168771340965631777267343787 : Int) * 1099511627776 * ((55 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G032082P03AtanDown * q11EdgeS004G032082P03AtanH0) = N3.frac (4847852764302489100703564036185685082618164371479654509439580668709322778657705075392042937119466749586102168771340965631777267343787) (((55 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (34145070897 : Int) * (2511517598243265249340545206107973662980990066159284837621079606183252847158146210626409967664903568235095961621331710307403841 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (85755946451079454591509298559190238159494690172261501275388895974808008040292007332930663126505609876055628773158762316000569814955115377 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS004G032082P03AtanDown * q11EdgeS004G032082P03AtanP6) = N3.frac (85755946451079454591509298559190238159494690172261501275388895974808008040292007332930663126505609876055628773158762316000569814955115377) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (85755946451079454591509298559190238159494690172261501275388895974808008040292007332930663126505609876055628773158762316000569814955115377 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (85755946451079454591509298559190238159494690172261501275388895974808008040292007332930663126505609876055628773158762316000569814955115377 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS004G032082P03AtanDown * q11EdgeS004G032082P03AtanP6) / (13 : Rat)) = N3.frac (85755946451079454591509298559190238159494690172261501275388895974808008040292007332930663126505609876055628773158762316000569814955115377) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((55 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt32 : ((4847852764302489100703564036185685082618164371479654509439580668709322778657705075392042937119466749586102168771340965631777267343787 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (85755946451079454591509298559190238159494690172261501275388895974808008040292007332930663126505609876055628773158762316000569814955115377 : Int) * ((55 * 2 ^ 440 : Nat) : Int)) * (((715 * 2 ^ 520 : Nat) : Int) : Int) = (76189026893920620459833414983147670699749798938149561468067082500464566938718586807538911540655692537961418018400612064631645137283071229026331638191622324921 : Int) * ((55 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS004G032082P03AtanDown * q11EdgeS004G032082P03AtanH0) - ((q11EdgeS004G032082P03AtanDown * q11EdgeS004G032082P03AtanP6) / (13 : Rat))) = N3.frac (76189026893920620459833414983147670699749798938149561468067082500464566938718586807538911540655692537961418018400612064631645137283071229026331638191622324921) (((715 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((55 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt37 : ((4847852764302489100703564036185685082618164371479654509439580668709322778657705075392042937119466749586102168771340965631777267343787 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (85755946451079454591509298559190238159494690172261501275388895974808008040292007332930663126505609876055628773158762316000569814955115377 : Int) * ((55 * 2 ^ 440 : Nat) : Int)) * (((715 * 2 ^ 520 : Nat) : Int) : Int) = (76189026893920620469266569092766410704815821779660487665611498419413332079011365364767792425087813344583790962316229150997764302330535083786394317836685016391 : Int) * ((55 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS004G032082P03AtanDown * q11EdgeS004G032082P03AtanH0) + ((q11EdgeS004G032082P03AtanDown * q11EdgeS004G032082P03AtanP6) / (13 : Rat))) = N3.frac (76189026893920620469266569092766410704815821779660487665611498419413332079011365364767792425087813344583790962316229150997764302330535083786394317836685016391) (((715 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((17072535449 : Int) * 1099511627776 - (34145070897 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS004G032082P03AtanUp - q11EdgeS004G032082P03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt47 : ((76189026893920620469266569092766410704815821779660487665611498419413332079011365364767792425087813344583790962316229150997764302330535083786394317836685016391 : Int) * 1099511627776 + (1 : Int) * ((715 * 2 ^ 520 : Nat) : Int)) * (((715 * 2 ^ 520 : Nat) : Int) : Int) = (76189026896152670682742503538204252724117935688270735337616952792277629305143506158023924843473832208274187721695505406749570037700780386397085441830682492231 : Int) * ((715 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS004G032082P03AtanDown * q11EdgeS004G032082P03AtanH0) + ((q11EdgeS004G032082P03AtanDown * q11EdgeS004G032082P03AtanP6) / (13 : Rat))) + (q11EdgeS004G032082P03AtanUp - q11EdgeS004G032082P03AtanDown)) = N3.frac (76189026896152670682742503538204252724117935688270735337616952792277629305143506158023924843473832208274187721695505406749570037700780386397085441830682492231) (((715 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS004G032082P03AtanSeries.lo = N3.frac (76189026893920620459833414983147670699749798938149561468067082500464566938718586807538911540655692537961418018400612064631645137283071229026331638191622324921) (((715 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_49f9f5d6c418bcef
  have hBridge52 : q11EdgeS004G032082P03AtanSeries.hi = N3.frac (76189026896152670682742503538204252724117935688270735337616952792277629305143506158023924843473832208274187721695505406749570037700780386397085441830682492231) (((715 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_348c2a0c3054899b
  have hInt53 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt54 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt55 : (76189026893920620459833414983147670699749798938149561468067082500464566938718586807538911540655692537961418018400612064631645137283071229026331638191622324921 : Int) * ((715 * 2 ^ 520 : Nat) : Int) = (76189026893920620459833414983147670699749798938149561468067082500464566938718586807538911540655692537961418018400612064631645137283071229026331638191622324921 : Int) * ((715 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS004G032082P03AtanDown * q11EdgeS004G032082P03AtanH0) - ((q11EdgeS004G032082P03AtanDown * q11EdgeS004G032082P03AtanP6) / (13 : Rat))) = q11EdgeS004G032082P03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt58 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt59 : (76189026896152670682742503538204252724117935688270735337616952792277629305143506158023924843473832208274187721695505406749570037700780386397085441830682492231 : Int) * ((715 * 2 ^ 520 : Nat) : Int) = (76189026896152670682742503538204252724117935688270735337616952792277629305143506158023924843473832208274187721695505406749570037700780386397085441830682492231 : Int) * ((715 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS004G032082P03AtanDown * q11EdgeS004G032082P03AtanH0) + ((q11EdgeS004G032082P03AtanDown * q11EdgeS004G032082P03AtanP6) / (13 : Rat))) + (q11EdgeS004G032082P03AtanUp - q11EdgeS004G032082P03AtanDown)) = q11EdgeS004G032082P03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_1d01c746c131546a : q11EdgeS004G032082P03AtanShifted.lo = N3.frac (157875731541242085440128496360189959882632897704880586905409004217184455912859178748897522333571112154304532886653431972708578677596901911242196887315260713918048177655327593) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G032082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_dd9f589a473afff3 : q11EdgeS004G032082P03AtanShifted.hi = N3.frac (157875731541454950337414268084752917169226732227680343140982171389770352791128702373045304181609099072653473237646718424574948719610085844893074354885466294388418967670936727) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G032082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G032082P03AtanShifted_exact : atanS q11EdgeS004G032082P03AtanReduced = q11EdgeS004G032082P03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G032082P03AtanReduced q11EdgeS004G032082P03AtanRatio q11EdgeS004G032082P03AtanIndex q11EdgeS004G032082P03AtanSeries q11EdgeS004G032082P03AtanShifted
    q11EdgeS004G032082P03AtanIndex_exact q11EdgeS004G032082P03AtanRatio_exact q11EdgeS004G032082P03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 3).lo = N3.frac (643501108793284386802) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 3).hi = N3.frac (643501108793284386803) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G032082P03AtanSeries.lo = N3.frac (76189026893920620459833414983147670699749798938149561468067082500464566938718586807538911540655692537961418018400612064631645137283071229026331638191622324921) (((715 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_49f9f5d6c418bcef
  have hBridge9 : q11EdgeS004G032082P03AtanSeries.hi = N3.frac (76189026896152670682742503538204252724117935688270735337616952792277629305143506158023924843473832208274187721695505406749570037700780386397085441830682492231) (((715 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_348c2a0c3054899b
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt12 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt13 : ((643501108793284386802 : Int) * ((715 * 2 ^ 520 : Nat) : Int) + (76189026893920620459833414983147670699749798938149561468067082500464566938718586807538911540655692537961418018400612064631645137283071229026331638191622324921 : Int) * 1000000000000000000000) * (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) = (157875731541242085440128496360189959882632897704880586905409004217184455912859178748897522333571112154304532886653431972708578677596901911242196887315260713918048177655327593 : Int) * 1000000000000000000000 * ((715 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 3).lo + q11EdgeS004G032082P03AtanSeries.lo) = N3.frac (157875731541242085440128496360189959882632897704880586905409004217184455912859178748897522333571112154304532886653431972708578677596901911242196887315260713918048177655327593) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt17 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt18 : ((643501108793284386803 : Int) * ((715 * 2 ^ 520 : Nat) : Int) + (76189026896152670682742503538204252724117935688270735337616952792277629305143506158023924843473832208274187721695505406749570037700780386397085441830682492231 : Int) * 1000000000000000000000) * (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) = (157875731541454950337414268084752917169226732227680343140982171389770352791128702373045304181609099072653473237646718424574948719610085844893074354885466294388418967670936727 : Int) * 1000000000000000000000 * ((715 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 3).hi + q11EdgeS004G032082P03AtanSeries.hi) = N3.frac (157875731541454950337414268084752917169226732227680343140982171389770352791128702373045304181609099072653473237646718424574948719610085844893074354885466294388418967670936727) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G032082P03AtanShifted.lo = N3.frac (157875731541242085440128496360189959882632897704880586905409004217184455912859178748897522333571112154304532886653431972708578677596901911242196887315260713918048177655327593) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1d01c746c131546a
  have hBridge21 : q11EdgeS004G032082P03AtanShifted.hi = N3.frac (157875731541454950337414268084752917169226732227680343140982171389770352791128702373045304181609099072653473237646718424574948719610085844893074354885466294388418967670936727) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_dd9f589a473afff3
  have hInt22 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt23 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt24 : (157875731541242085440128496360189959882632897704880586905409004217184455912859178748897522333571112154304532886653431972708578677596901911242196887315260713918048177655327593 : Int) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) = (157875731541242085440128496360189959882632897704880586905409004217184455912859178748897522333571112154304532886653431972708578677596901911242196887315260713918048177655327593 : Int) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 3).lo + q11EdgeS004G032082P03AtanSeries.lo) = q11EdgeS004G032082P03AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt27 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt28 : (157875731541454950337414268084752917169226732227680343140982171389770352791128702373045304181609099072653473237646718424574948719610085844893074354885466294388418967670936727 : Int) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) = (157875731541454950337414268084752917169226732227680343140982171389770352791128702373045304181609099072653473237646718424574948719610085844893074354885466294388418967670936727 : Int) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 3).hi + q11EdgeS004G032082P03AtanSeries.hi) = q11EdgeS004G032082P03AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G032082P03AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_5871dea2d4e5bef6 : q11EdgeS004G032082P03AtanPositive.lo = N3.frac (209765109386489445376442376801999439289970614025207380000093738557414046481644339731853202924738319204912825587716029105746149938480899796489525200330643930111341662998047593) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G032082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_fc0b9a4b6e8b3141 : q11EdgeS004G032082P03AtanPositive.hi = N3.frac (209765109386702310274898385668885267295094163864623002932584355261460339022154140020095352604990977276632534996715826293793961970069686455526197837116003538598277401626858647) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G032082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G032082P03AtanPositive_exact : atanP q11EdgeS004G032082P03AtanMagnitude = q11EdgeS004G032082P03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G032082P03AtanMagnitude q11EdgeS004G032082P03AtanReduced q11EdgeS004G032082P03AtanShifted q11EdgeS004G032082P03AtanPositive
    q11EdgeS004G032082P03AtanReduced_exact q11EdgeS004G032082P03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G032082P03AtanMagnitude = N3.frac (121352804190836844111) (97043430903125000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (97043430903125000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 97043430903124999999 rfl
  have hInt7 : (1 : Int) * 97043430903125000000 < (121352804190836844111 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24309373287711844110 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G032082P03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G032082P03AtanShifted.lo = N3.frac (157875731541242085440128496360189959882632897704880586905409004217184455912859178748897522333571112154304532886653431972708578677596901911242196887315260713918048177655327593) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1d01c746c131546a
  have hBridge24 : q11EdgeS004G032082P03AtanShifted.hi = N3.frac (157875731541454950337414268084752917169226732227680343140982171389770352791128702373045304181609099072653473237646718424574948719610085844893074354885466294388418967670936727) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_dd9f589a473afff3
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt32 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt33 : ((157079632679489661923 : Int) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) - (157875731541454950337414268084752917169226732227680343140982171389770352791128702373045304181609099072653473237646718424574948719610085844893074354885466294388418967670936727 : Int) * 100000000000000000000) * (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) = (209765109386489445376442376801999439289970614025207380000093738557414046481644339731853202924738319204912825587716029105746149938480899796489525200330643930111341662998047593 : Int) * 100000000000000000000 * ((68187713623046875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G032082P03AtanShifted.hi) = N3.frac (209765109386489445376442376801999439289970614025207380000093738557414046481644339731853202924738319204912825587716029105746149938480899796489525200330643930111341662998047593) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt42 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt43 : ((314159265358979323847 : Int) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) - (157875731541242085440128496360189959882632897704880586905409004217184455912859178748897522333571112154304532886653431972708578677596901911242196887315260713918048177655327593 : Int) * 200000000000000000000) * (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) = (209765109386702310274898385668885267295094163864623002932584355261460339022154140020095352604990977276632534996715826293793961970069686455526197837116003538598277401626858647 : Int) * 200000000000000000000 * ((68187713623046875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G032082P03AtanShifted.lo) = N3.frac (209765109386702310274898385668885267295094163864623002932584355261460339022154140020095352604990977276632534996715826293793961970069686455526197837116003538598277401626858647) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G032082P03AtanPositive.lo = N3.frac (209765109386489445376442376801999439289970614025207380000093738557414046481644339731853202924738319204912825587716029105746149938480899796489525200330643930111341662998047593) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5871dea2d4e5bef6
  have hBridge46 : q11EdgeS004G032082P03AtanPositive.hi = N3.frac (209765109386702310274898385668885267295094163864623002932584355261460339022154140020095352604990977276632534996715826293793961970069686455526197837116003538598277401626858647) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fc0b9a4b6e8b3141
  have hInt47 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt48 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt49 : (209765109386489445376442376801999439289970614025207380000093738557414046481644339731853202924738319204912825587716029105746149938480899796489525200330643930111341662998047593 : Int) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) = (209765109386489445376442376801999439289970614025207380000093738557414046481644339731853202924738319204912825587716029105746149938480899796489525200330643930111341662998047593 : Int) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G032082P03AtanShifted.hi) = q11EdgeS004G032082P03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt52 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt53 : (209765109386702310274898385668885267295094163864623002932584355261460339022154140020095352604990977276632534996715826293793961970069686455526197837116003538598277401626858647 : Int) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) = (209765109386702310274898385668885267295094163864623002932584355261460339022154140020095352604990977276632534996715826293793961970069686455526197837116003538598277401626858647 : Int) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G032082P03AtanShifted.lo) = q11EdgeS004G032082P03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G032082P03AtanValue_exact : atanI q11EdgeS004G032082P03AtanArgument = q11EdgeS004G032082P03AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G032082P03AtanArgument q11EdgeS004G032082P03AtanMagnitude q11EdgeS004G032082P03AtanPositive q11EdgeS004G032082P03AtanValue
    q11EdgeS004G032082P03AtanMagnitude_exact q11EdgeS004G032082P03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G032082P03AtanArgument = N3.frac (121352804190836844111) (97043430903125000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (97043430903125000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 97043430903124999999 rfl
  have hInt7 : (0 : Int) * 97043430903125000000 ≤ (121352804190836844111 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 121352804190836844111 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G032082P03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G032082P03AtanPositive.lo = N3.frac (209765109386489445376442376801999439289970614025207380000093738557414046481644339731853202924738319204912825587716029105746149938480899796489525200330643930111341662998047593) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5871dea2d4e5bef6
  have hBridge10 : q11EdgeS004G032082P03AtanPositive.hi = N3.frac (209765109386702310274898385668885267295094163864623002932584355261460339022154140020095352604990977276632534996715826293793961970069686455526197837116003538598277401626858647) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fc0b9a4b6e8b3141
  have hInt11 : 0 < ((68187713623046875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt12 : (985437773810 : Int) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) ≤ (209765109386489445376442376801999439289970614025207380000093738557414046481644339731853202924738319204912825587716029105746149938480899796489525200330643930111341662998047593 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 64536164824039213632948598344988372990009963903470877118293012859465003883518894944934098135100069521399753476589964297370338943718430614769436847432212802270137289348743168 rfl
  have hInt13 : (209765109386489445376442376801999439289970614025207380000093738557414046481644339731853202924738319204912825587716029105746149938480899796489525200330643930111341662998047593 : Int) * 1099511627776 < ((985437773810 : Int)+1) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 169511263640534930072994464978184966393479942388608255329762319959408562559415335729219713466202077714888644438530580779788694899312374988543552875208171197729862710651256831 rfl
  have hBridge14 : (rdn q11EdgeS004G032082P03AtanPositive.lo) = N3.frac (985437773810) 1099511627776 := root129_rdn_cert (985437773810 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((68187713623046875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt16 : ((985437773812 : Int)-1) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) < (209765109386702310274898385668885267295094163864623002932584355261460339022154140020095352604990977276632534996715826293793961970069686455526197837116003538598277401626858647 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 64536167357204328284931588880776185533855032719184274782272836914408373246384652858818285921080966196181305845786797787675656046892255962165206177784607212343061524430979071 rfl
  have hInt17 : (209765109386702310274898385668885267295094163864623002932584355261460339022154140020095352604990977276632534996715826293793961970069686455526197837116003538598277401626858647 : Int) * 1099511627776 ≤ (985437773812 : Int) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 169511261107369815421011474442397153849634873572894857665782495904465193196549577815335525680221181040107092069333747289483377796138549641147783544855776787656938475569020928 rfl
  have hBridge18 : (rup q11EdgeS004G032082P03AtanPositive.hi) = N3.frac (985437773812) 1099511627776 := root129_rup_cert (985437773812 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G032082P03AtanValue.lo = N3.frac (492718886905) (549755813888) := rfl
  have hBridge20 : q11EdgeS004G032082P03AtanValue.hi = N3.frac (246359443453) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (985437773810 : Int) * 549755813888 = (492718886905 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G032082P03AtanPositive.lo) = q11EdgeS004G032082P03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (985437773812 : Int) * 274877906944 = (246359443453 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G032082P03AtanPositive.hi) = q11EdgeS004G032082P03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G032082P03 : EV := ⟨⟨((96586277649 : Rat) / 549755813888), ((96586277651 : Rat) / 549755813888)⟩, ⟨((472428371313 : Rat) / 1099511627776), ((944856742627 : Rat) / 2199023255552)⟩, ⟨((492718886905 : Rat) / 549755813888), ((246359443453 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS004G032082P03AtU_exact : edge q11EdgeS004G032082P03U q11EdgeS004G032082Y = q11EdgeS004G032082P03 := by
  refine q11Edge082_exact q11EdgeS004G032082P03U q11EdgeS004G032082Y q11EdgeS004G032082P03LogArgument q11EdgeS004G032082P03AtanArgument q11EdgeS004G032082P03LogValue q11EdgeS004G032082P03AtanValue q11EdgeS004G032082P03
    q11EdgeS004G032082P03LogArgument_exact q11EdgeS004G032082P03AtanArgument_exact q11EdgeS004G032082P03LogValue_exact q11EdgeS004G032082P03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G032082P03U = N3.frac (121352804190836844111) (101111417452480851250) := rfl
  have hBridge5 : q11EdgeS004G032082Y = N3.frac (77634744722500000) (80889133961984681) := rfl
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
  have hInt17 : 0 < (101111417452480851250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 101111417452480851249 rfl
  have hInt18 : (0 : Int) * 101111417452480851250 ≤ (121352804190836844111 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 121352804190836844111 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G032082P03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (80889133961984681 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 80889133961984680 rfl
  have hInt22 : (0 : Int) * 80889133961984681 ≤ (77634744722500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 77634744722500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G032082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G032082P03LogValue.lo = N3.frac (472428371313) (549755813888) := rfl
  have hBridge25 : q11EdgeS004G032082P03LogValue.hi = N3.frac (944856742627) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (472428371313 : Int) * (1099511627776 : Int) = (472428371313 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G032082P03LogValue.lo) = N3.frac (472428371313) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (944856742627 : Int) * (2199023255552 : Int) = (944856742627 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G032082P03LogValue.hi) = N3.frac (944856742627) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G032082P03AtanValue.lo = N3.frac (492718886905) (549755813888) := rfl
  have hBridge37 : q11EdgeS004G032082P03AtanValue.hi = N3.frac (246359443453) (274877906944) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((472428371313 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-627083256463 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G032082P03LogValue.lo) - (1 : Rat)) = N3.frac (-627083256463) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (101111417452480851250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (111173179189915875887357624320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (121352804190836844111 : Int) * (-627083256463 : Int) * (111173179189915875887357624320000 : Int) = (-76098311632906761910247764239393 : Int) * 101111417452480851250 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS004G032082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G032082P03LogValue.lo) - (1 : Rat))) = N3.frac (-76098311632906761910247764239393) (111173179189915875887357624320000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (80889133961984681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1389664739873948448591970304 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (77634744722500000 : Int) * (492718886905 : Int) * (1389664739873948448591970304 : Int) = (1195378281400750722151953125 : Int) * 80889133961984681 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS004G032082Y * q11EdgeS004G032082P03AtanValue.lo) = N3.frac (1195378281400750722151953125) (1389664739873948448591970304) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (111173179189915875887357624320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1389664739873948448591970304 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (111173179189915875887357624320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-76098311632906761910247764239393 : Int) * 1389664739873948448591970304 + (1195378281400750722151953125 : Int) * 111173179189915875887357624320000) * (111173179189915875887357624320000 : Int) = (19531950879153295861908485760607 : Int) * 111173179189915875887357624320000 * 1389664739873948448591970304 := rfl
  have hBridge57 : ((q11EdgeS004G032082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G032082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS004G032082Y * q11EdgeS004G032082P03AtanValue.lo)) = N3.frac (19531950879153295861908485760607) (111173179189915875887357624320000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((944856742627 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1254166512925 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G032082P03LogValue.hi) - (1 : Rat)) = N3.frac (-1254166512925) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (101111417452480851250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (8893854335193270070988609945600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (121352804190836844111 : Int) * (-1254166512925 : Int) * (8893854335193270070988609945600 : Int) = (-6087864930627686840652187665387 : Int) * 101111417452480851250 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS004G032082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G032082P03LogValue.hi) - (1 : Rat))) = N3.frac (-6087864930627686840652187665387) (8893854335193270070988609945600) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (80889133961984681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (694832369936974224295985152 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (77634744722500000 : Int) * (246359443453 : Int) * (694832369936974224295985152 : Int) = (597689140701588403962265625 : Int) * 80889133961984681 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS004G032082Y * q11EdgeS004G032082P03AtanValue.hi) = N3.frac (597689140701588403962265625) (694832369936974224295985152) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (8893854335193270070988609945600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (694832369936974224295985152 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (8893854335193270070988609945600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-6087864930627686840652187665387 : Int) * 694832369936974224295985152 + (597689140701588403962265625 : Int) * 8893854335193270070988609945600) * (8893854335193270070988609945600 : Int) = (1562556070352644730064812334613 : Int) * 8893854335193270070988609945600 * 694832369936974224295985152 := rfl
  have hBridge77 : ((q11EdgeS004G032082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G032082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS004G032082Y * q11EdgeS004G032082P03AtanValue.hi)) = N3.frac (1562556070352644730064812334613) (8893854335193270070988609945600) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (111173179189915875887357624320000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (193172555298 : Int) * 111173179189915875887357624320000 ≤ (19531950879153295861908485760607 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 60227218943628589535210380460032 rfl
  have hInt80 : (19531950879153295861908485760607 : Int) * 1099511627776 < ((193172555298 : Int)+1) * 111173179189915875887357624320000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50945960246287286352147243859967 rfl
  have hBridge81 : (rdn ((q11EdgeS004G032082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G032082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS004G032082Y * q11EdgeS004G032082P03AtanValue.lo))) = N3.frac (193172555298) 1099511627776 := root129_rdn_cert (193172555298 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (8893854335193270070988609945600 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((193172555302 : Int)-1) * 8893854335193270070988609945600 < (1562556070352644730064812334613 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 545828189114485552767815385087 rfl
  have hInt84 : (1562556070352644730064812334613 : Int) * 1099511627776 ≤ (193172555302 : Int) * 8893854335193270070988609945600 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8348026146078784518220794560512 rfl
  have hBridge85 : (rup ((q11EdgeS004G032082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G032082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS004G032082Y * q11EdgeS004G032082P03AtanValue.hi))) = N3.frac (193172555302) 1099511627776 := root129_rup_cert (193172555302 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G032082P03.g.lo = N3.frac (96586277649) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (193172555298 : Int) * 549755813888 = (96586277649 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G032082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G032082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS004G032082Y * q11EdgeS004G032082P03AtanValue.lo))) = q11EdgeS004G032082P03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G032082P03.g.hi = N3.frac (96586277651) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (193172555302 : Int) * 549755813888 = (96586277651 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G032082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G032082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS004G032082Y * q11EdgeS004G032082P03AtanValue.hi))) = q11EdgeS004G032082P03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G032082P03.l.lo = N3.frac (472428371313) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (472428371313 : Int) * 1099511627776 = (472428371313 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G032082P03LogValue.lo) = q11EdgeS004G032082P03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G032082P03.l.hi = N3.frac (944856742627) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (944856742627 : Int) * 2199023255552 = (944856742627 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G032082P03LogValue.hi) = q11EdgeS004G032082P03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G032082P03.a.lo = N3.frac (492718886905) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (492718886905 : Int) * 549755813888 = (492718886905 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS004G032082P03AtanValue.lo = q11EdgeS004G032082P03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G032082P03.a.hi = N3.frac (246359443453) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (246359443453 : Int) * 274877906944 = (246359443453 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS004G032082P03AtanValue.hi = q11EdgeS004G032082P03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G032082P03_exact : edge (q11EdgeS004G032082X - pinnedEdge 3) q11EdgeS004G032082Y = q11EdgeS004G032082P03 := by
  rw [q11EdgeS004G032082P03U_exact]
  exact q11EdgeS004G032082P03AtU_exact

end Li2Lean.P0.Q11Data
end
