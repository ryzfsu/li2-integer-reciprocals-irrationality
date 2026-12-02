/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S004G031.Coordinates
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
def q11EdgeS004G031082P03U : Rat := ((1957990131641071016919 : Rat) / 1596697456603365561250)
def q11EdgeS004G031082P03LogArgument : Rat := ((6106370520820955284894950351511560784252561 : Rat) / 2549442767923656449735824360502527501562500)
def q11EdgeS004G031082P03AtanArgument : Rat := ((1957990131641071016919 : Rat) / 1507529490662500000000)
theorem q11EdgeS004G031082P03U_exact : q11EdgeS004G031082X - pinnedEdge 3 = q11EdgeS004G031082P03U := by
  have hBridge1 : q11EdgeS004G031082X = N3.frac (11823704168072697970801) (6386789826413462245000) := rfl
  have hBridge2 : pinnedEdge 3 = N3.frac (20) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (6386789826413462245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1596697456603365561250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((11823704168072697970801 : Int) * 32 - (20 : Int) * 6386789826413462245000) * (1596697456603365561250 : Int) = (1957990131641071016919 : Int) * 6386789826413462245000 * 32 := rfl
  have hBridge7 : (q11EdgeS004G031082X - pinnedEdge 3) = N3.frac (1957990131641071016919) (1596697456603365561250) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G031082P03U = N3.frac (1957990131641071016919) (1596697456603365561250) := rfl
  have hInt9 : (1596697456603365561250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1596697456603365561250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1957990131641071016919 : Int) * 1596697456603365561250 = (1957990131641071016919 : Int) * 1596697456603365561250 := rfl
  have hBridge12 : (q11EdgeS004G031082X - pinnedEdge 3) = q11EdgeS004G031082P03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G031082P03LogArgument_exact : q11EdgeS004G031082P03U ^ 2 + q11EdgeS004G031082Y ^ 2 = q11EdgeS004G031082P03LogArgument := by
  have hBridge1 : q11EdgeS004G031082P03U = N3.frac (1957990131641071016919) (1596697456603365561250) := rfl
  have hInt2 : (1596697456603365561250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1596697456603365561250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2549442767923656449735824360502527501562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1957990131641071016919 : Int) * (1957990131641071016919 : Int) * (2549442767923656449735824360502527501562500 : Int) = (3833725355603818610206044101511560784252561 : Int) * 1596697456603365561250 * 1596697456603365561250 := rfl
  have hBridge6 : (q11EdgeS004G031082P03U * q11EdgeS004G031082P03U) = N3.frac (3833725355603818610206044101511560784252561) (2549442767923656449735824360502527501562500) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G031082P03U ^ 2) = (q11EdgeS004G031082P03U * q11EdgeS004G031082P03U) := pow_two q11EdgeS004G031082P03U
  have hBridge8 : (q11EdgeS004G031082P03U ^ 2) = N3.frac (3833725355603818610206044101511560784252561) (2549442767923656449735824360502527501562500) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G031082Y = N3.frac (1206023592530000000) (1277357965282692449) := rfl
  have hInt10 : (1277357965282692449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1277357965282692449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1631643371471140127830927590721617601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1206023592530000000 : Int) * (1206023592530000000 : Int) * (1631643371471140127830927590721617601 : Int) = (1454492905738967471800900000000000000 : Int) * 1277357965282692449 * 1277357965282692449 := rfl
  have hBridge14 : (q11EdgeS004G031082Y * q11EdgeS004G031082Y) = N3.frac (1454492905738967471800900000000000000) (1631643371471140127830927590721617601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G031082Y ^ 2) = (q11EdgeS004G031082Y * q11EdgeS004G031082Y) := pow_two q11EdgeS004G031082Y
  have hBridge16 : (q11EdgeS004G031082Y ^ 2) = N3.frac (1454492905738967471800900000000000000) (1631643371471140127830927590721617601) := hBridge15.trans hBridge14
  have hInt17 : (2549442767923656449735824360502527501562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1631643371471140127830927590721617601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2549442767923656449735824360502527501562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((3833725355603818610206044101511560784252561 : Int) * 1631643371471140127830927590721617601 + (1454492905738967471800900000000000000 : Int) * 2549442767923656449735824360502527501562500) * (2549442767923656449735824360502527501562500 : Int) = (6106370520820955284894950351511560784252561 : Int) * 2549442767923656449735824360502527501562500 * 1631643371471140127830927590721617601 := rfl
  have hBridge21 : ((q11EdgeS004G031082P03U ^ 2) + (q11EdgeS004G031082Y ^ 2)) = N3.frac (6106370520820955284894950351511560784252561) (2549442767923656449735824360502527501562500) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G031082P03LogArgument = N3.frac (6106370520820955284894950351511560784252561) (2549442767923656449735824360502527501562500) := rfl
  have hInt23 : (2549442767923656449735824360502527501562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2549442767923656449735824360502527501562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6106370520820955284894950351511560784252561 : Int) * 2549442767923656449735824360502527501562500 = (6106370520820955284894950351511560784252561 : Int) * 2549442767923656449735824360502527501562500 := rfl
  have hBridge26 : ((q11EdgeS004G031082P03U ^ 2) + (q11EdgeS004G031082Y ^ 2)) = q11EdgeS004G031082P03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G031082P03AtanArgument_exact : q11EdgeS004G031082P03U / q11EdgeS004G031082Y = q11EdgeS004G031082P03AtanArgument := by
  have hBridge1 : q11EdgeS004G031082P03U = N3.frac (1957990131641071016919) (1596697456603365561250) := rfl
  have hBridge2 : q11EdgeS004G031082Y = N3.frac (1206023592530000000) (1277357965282692449) := rfl
  have hInt3 : (1596697456603365561250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1277357965282692449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1507529490662500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1206023592530000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1957990131641071016919 : Int) * 1277357965282692449 * (1507529490662500000000 : Int) = (1957990131641071016919 : Int) * 1596697456603365561250 * (1206023592530000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G031082P03U / q11EdgeS004G031082Y) = N3.frac (1957990131641071016919) (1507529490662500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G031082P03AtanArgument = N3.frac (1957990131641071016919) (1507529490662500000000) := rfl
  have hInt10 : (1507529490662500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1507529490662500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1957990131641071016919 : Int) * 1507529490662500000000 = (1957990131641071016919 : Int) * 1507529490662500000000 := rfl
  have hBridge13 : (q11EdgeS004G031082P03U / q11EdgeS004G031082Y) = q11EdgeS004G031082P03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G031082P03LogK : Int := 1
def q11EdgeS004G031082P03LogDown : Rat := ((329190827287 : Rat) / 274877906944)
def q11EdgeS004G031082P03LogUp : Rat := ((1316763309149 : Rat) / 1099511627776)
def q11EdgeS004G031082P03LogY : Rat := ((54312920343 : Rat) / 604068734231)
theorem q11EdgeS004G031082P03LogK_exact : logRed q11EdgeS004G031082P03LogArgument = q11EdgeS004G031082P03LogK := by
  have hBridge1 : q11EdgeS004G031082P03LogArgument = N3.frac (6106370520820955284894950351511560784252561) (2549442767923656449735824360502527501562500) := rfl
  have hInt2 : (2549442767923656449735824360502527501562500 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-1237360322743272333070855257215824566054959 : Int) * 6106370520820955284894950351511560784252561 + (2963698849606527229703913830977513037270568 : Int) * 2549442767923656449735824360502527501562500 = 1 := rfl
  have hBridge4 : q11EdgeS004G031082P03LogArgument.num = (6106370520820955284894950351511560784252561 : Int) ∧ q11EdgeS004G031082P03LogArgument.den = (2549442767923656449735824360502527501562500 : Nat) := N3.canonical hInt2 (-1237360322743272333070855257215824566054959) (2963698849606527229703913830977513037270568) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 142 ≤ 6106370520820955284894950351511560784252561 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (6106370520820955284894950351511560784252561 : Nat) < 2 ^ (142 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 6106370520820955284894950351511560784252561 = 142 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 2549442767923656449735824360502527501562500 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (2549442767923656449735824360502527501562500 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 2549442767923656449735824360502527501562500 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (2549442767923656449735824360502527501562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (10197771071694625798943297442010110006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (6106370520820955284894950351511560784252561 : Int) * 1 * (10197771071694625798943297442010110006250000 : Int) = (6106370520820955284894950351511560784252561 : Int) * 2549442767923656449735824360502527501562500 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS004G031082P03LogArgument / pow2z (2 : Int)) = N3.frac (6106370520820955284894950351511560784252561) (10197771071694625798943297442010110006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (10197771071694625798943297442010110006250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10197771071694625798943297442010110006249999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (6106370520820955284894950351511560784252561 : Int) * 3 ≤ (4 : Int) * 10197771071694625798943297442010110006250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 22471972724315637341088338713505757672242317 rfl
  have hBridge42 : (q11EdgeS004G031082P03LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (10197771071694625798943297442010110006250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10197771071694625798943297442010110006249999 rfl
  have hInt44 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt45 : (6106370520820955284894950351511560784252561 : Int) * 3 < (2 : Int) * 10197771071694625798943297442010110006250000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2076430580926385743201743829485537659742316 rfl
  have hBridge46 : (q11EdgeS004G031082P03LogArgument / pow2z (2 : Int)) < ((2 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge38] using N3.lt hInt43 hInt44 hInt45
  have hInt47 : (142 : Int) - 140 = 2 := rfl
  have he : (Nat.log2 q11EdgeS004G031082P03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G031082P03LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 6106370520820955284894950351511560784252561 : Int) - (Nat.log2 2549442767923656449735824360502527501562500 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_lower q11EdgeS004G031082P03LogArgument 2 he hBridge42 hBridge46
theorem q11EdgeS004G031082P03LogDown_exact : rdn (q11EdgeS004G031082P03LogArgument / pow2z q11EdgeS004G031082P03LogK) = q11EdgeS004G031082P03LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G031082P03LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G031082P03LogK]
  have hBridge8 : pow2z q11EdgeS004G031082P03LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G031082P03LogArgument = N3.frac (6106370520820955284894950351511560784252561) (2549442767923656449735824360502527501562500) := rfl
  have hInt10 : (2549442767923656449735824360502527501562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5098885535847312899471648721005055003125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6106370520820955284894950351511560784252561 : Int) * 1 * (5098885535847312899471648721005055003125000 : Int) = (6106370520820955284894950351511560784252561 : Int) * 2549442767923656449735824360502527501562500 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G031082P03LogArgument / pow2z q11EdgeS004G031082P03LogK) = N3.frac (6106370520820955284894950351511560784252561) (5098885535847312899471648721005055003125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (5098885535847312899471648721005055003125000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1316763309148 : Int) * 5098885535847312899471648721005055003125000 ≤ (6106370520820955284894950351511560784252561 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2048533574081855475141537625272011519234336 rfl
  have hInt18 : (6106370520820955284894950351511560784252561 : Int) * 1099511627776 < ((1316763309148 : Int)+1) * 5098885535847312899471648721005055003125000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3050351961765457424330111095733043483890663 rfl
  have hBridge19 : (rdn (q11EdgeS004G031082P03LogArgument / pow2z q11EdgeS004G031082P03LogK)) = N3.frac (1316763309148) 1099511627776 := root129_rdn_cert (1316763309148 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G031082P03LogDown = N3.frac (329190827287) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1316763309148 : Int) * 274877906944 = (329190827287 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G031082P03LogArgument / pow2z q11EdgeS004G031082P03LogK)) = q11EdgeS004G031082P03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G031082P03LogUp_exact : rup (q11EdgeS004G031082P03LogArgument / pow2z q11EdgeS004G031082P03LogK) = q11EdgeS004G031082P03LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G031082P03LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G031082P03LogK]
  have hBridge8 : pow2z q11EdgeS004G031082P03LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G031082P03LogArgument = N3.frac (6106370520820955284894950351511560784252561) (2549442767923656449735824360502527501562500) := rfl
  have hInt10 : (2549442767923656449735824360502527501562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5098885535847312899471648721005055003125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6106370520820955284894950351511560784252561 : Int) * 1 * (5098885535847312899471648721005055003125000 : Int) = (6106370520820955284894950351511560784252561 : Int) * 2549442767923656449735824360502527501562500 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G031082P03LogArgument / pow2z q11EdgeS004G031082P03LogK) = N3.frac (6106370520820955284894950351511560784252561) (5098885535847312899471648721005055003125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (5098885535847312899471648721005055003125000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1316763309149 : Int)-1) * 5098885535847312899471648721005055003125000 < (6106370520820955284894950351511560784252561 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2048533574081855475141537625272011519234335 rfl
  have hInt18 : (6106370520820955284894950351511560784252561 : Int) * 1099511627776 ≤ (1316763309149 : Int) * 5098885535847312899471648721005055003125000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3050351961765457424330111095733043483890664 rfl
  have hBridge19 : (rup (q11EdgeS004G031082P03LogArgument / pow2z q11EdgeS004G031082P03LogK)) = N3.frac (1316763309149) 1099511627776 := root129_rup_cert (1316763309149 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G031082P03LogUp = N3.frac (1316763309149) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1316763309149 : Int) * 1099511627776 = (1316763309149 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G031082P03LogArgument / pow2z q11EdgeS004G031082P03LogK)) = q11EdgeS004G031082P03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G031082P03LogY_exact : logCoordinate q11EdgeS004G031082P03LogDown = q11EdgeS004G031082P03LogY := by
  have hBridge1 : q11EdgeS004G031082P03LogDown = N3.frac (329190827287) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((329190827287 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (54312920343 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS004G031082P03LogDown - (1 : Rat)) = N3.frac (54312920343) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((329190827287 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (604068734231 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS004G031082P03LogDown + (1 : Rat)) = N3.frac (604068734231) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (604068734231 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (604068734231 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (54312920343 : Int) * 274877906944 * (604068734231 : Int) = (54312920343 : Int) * 274877906944 * (604068734231 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G031082P03LogDown - (1 : Rat)) / (q11EdgeS004G031082P03LogDown + (1 : Rat))) = N3.frac (54312920343) (604068734231) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G031082P03LogDown = ((q11EdgeS004G031082P03LogDown - (1 : Rat)) / (q11EdgeS004G031082P03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G031082P03LogDown = N3.frac (54312920343) (604068734231) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G031082P03LogY = N3.frac (54312920343) (604068734231) := rfl
  have hInt23 : (604068734231 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (604068734231 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (54312920343 : Int) * 604068734231 = (54312920343 : Int) * 604068734231 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G031082P03LogDown = q11EdgeS004G031082P03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G031082P03LogH0 : Rat := ((227041915011539128223255672937015653948095659333115174950987723427258481206262948249987597068761684661421222288960616932 : Rat) / 226428777921051139095839046102536707953099096793390349302181559380881976088908768499557050489174701610926017307774198035)
def q11EdgeS004G031082P03LogH1 : Rat := ((623551794694317300619933878151951101498948880476987951393112964158850966037616187329619057454659 : Rat) / 1861573387021337598348717795313140979820508057807505614259826504294576702180276441499629797339305)
def q11EdgeS004G031082P03LogH2 : Rat := ((342083823535977787645734794331431257848140182819981143287159243385839392 : Rat) / 1700537413566551649480250710385505955538450146288569351074059068483110835)
def q11EdgeS004G031082P03LogH3 : Rat := ((133994054078087946846795154932030910143878064805 : Rat) / 932059143658075065484161115800646953426855606247)
def q11EdgeS004G031082P03LogH4 : Rat := ((367312584752321199264892 : Rat) / 3284091321078982600452249)
def q11EdgeS004G031082P03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G031082P03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G031082P03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G031082P03LogP1 : Rat := ((2949893316185063237649 : Rat) / 364899035675442511161361)
def q11EdgeS004G031082P03LogP2 : Rat := ((8701870576873309471590457710097130251047201 : Rat) / 133151306236867866497737302257235279060979372321)
def q11EdgeS004G031082P03LogP3 : Rat := ((25669589853026036131602929082502257727549929792930971189779270449 : Rat) / 48586783244758618556578591725300170158241432751101981459258830528088881)
def q11EdgeS004G031082P03LogP4 : Rat := ((75722551536653423765912893172902716129508495801848955313900887094407912290957129934401 : Rat) / 17729270352584167603321121860125152188766743407690529659617395278995968592193108966663140927041)
def q11EdgeS004G031082P03LogP5 : Rat := ((223373448662452924325998334905508396923372547133321109942201000757123382706193013407280375734437024043463249 : Rat) / 6469393654887175402738258460072477370088545622668295694348044553739485031111679099987344299690705760312171923079262801)
def q11EdgeS004G031082P03LogP6 : Rat := ((658927843222577235248212519882705954667928033385474017232896136717811206489549915559405740501239339650059663610523450154684661601 : Rat) / 2360675506073156834283295874930248102604243642484173792590246385896854312102963707311993143996772883664537519135526744374385527016326235832161)
theorem q11EdgeS004G031082P03LogH6_exact : hsum (q11EdgeS004G031082P03LogY ^ 2) 6 0 = q11EdgeS004G031082P03LogH6 := by
  have hBridge1 : q11EdgeS004G031082P03LogY = N3.frac (54312920343) (604068734231) := rfl
  have hInt2 : (604068734231 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (604068734231 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (364899035675442511161361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (54312920343 : Int) * (54312920343 : Int) * (364899035675442511161361 : Int) = (2949893316185063237649 : Int) * 604068734231 * 604068734231 := rfl
  have hBridge6 : (q11EdgeS004G031082P03LogY * q11EdgeS004G031082P03LogY) = N3.frac (2949893316185063237649) (364899035675442511161361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G031082P03LogY ^ 2) = (q11EdgeS004G031082P03LogY * q11EdgeS004G031082P03LogY) := pow_two q11EdgeS004G031082P03LogY
  have hBridge8 : (q11EdgeS004G031082P03LogY ^ 2) = N3.frac (2949893316185063237649) (364899035675442511161361) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G031082P03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G031082P03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G031082P03LogH5_exact : hsum (q11EdgeS004G031082P03LogY ^ 2) 5 1 = q11EdgeS004G031082P03LogH5 := by
  have hBridge1 : q11EdgeS004G031082P03LogY = N3.frac (54312920343) (604068734231) := rfl
  have hInt2 : (604068734231 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (604068734231 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (364899035675442511161361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (54312920343 : Int) * (54312920343 : Int) * (364899035675442511161361 : Int) = (2949893316185063237649 : Int) * 604068734231 * 604068734231 := rfl
  have hBridge6 : (q11EdgeS004G031082P03LogY * q11EdgeS004G031082P03LogY) = N3.frac (2949893316185063237649) (364899035675442511161361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G031082P03LogY ^ 2) = (q11EdgeS004G031082P03LogY * q11EdgeS004G031082P03LogY) := pow_two q11EdgeS004G031082P03LogY
  have hBridge8 : (q11EdgeS004G031082P03LogY ^ 2) = N3.frac (2949893316185063237649) (364899035675442511161361) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G031082P03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G031082P03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (364899035675442511161361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2949893316185063237649 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 364899035675442511161361 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G031082P03LogY ^ 2) * q11EdgeS004G031082P03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G031082P03LogY ^ 2) * q11EdgeS004G031082P03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G031082P03LogY ^ 2) * q11EdgeS004G031082P03LogH6)) = q11EdgeS004G031082P03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G031082P03LogY ^ 2) 5 0 q11EdgeS004G031082P03LogH6 q11EdgeS004G031082P03LogH5 q11EdgeS004G031082P03LogH6_exact hBridge32
theorem q11EdgeS004G031082P03LogH4_exact : hsum (q11EdgeS004G031082P03LogY ^ 2) 4 2 = q11EdgeS004G031082P03LogH4 := by
  have hBridge1 : q11EdgeS004G031082P03LogY = N3.frac (54312920343) (604068734231) := rfl
  have hInt2 : (604068734231 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (604068734231 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (364899035675442511161361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (54312920343 : Int) * (54312920343 : Int) * (364899035675442511161361 : Int) = (2949893316185063237649 : Int) * 604068734231 * 604068734231 := rfl
  have hBridge6 : (q11EdgeS004G031082P03LogY * q11EdgeS004G031082P03LogY) = N3.frac (2949893316185063237649) (364899035675442511161361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G031082P03LogY ^ 2) = (q11EdgeS004G031082P03LogY * q11EdgeS004G031082P03LogY) := pow_two q11EdgeS004G031082P03LogY
  have hBridge8 : (q11EdgeS004G031082P03LogY ^ 2) = N3.frac (2949893316185063237649) (364899035675442511161361) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G031082P03LogH4 = N3.frac (367312584752321199264892) (3284091321078982600452249) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G031082P03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (364899035675442511161361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (364899035675442511161361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2949893316185063237649 : Int) * (1 : Int) * (364899035675442511161361 : Int) = (268172119653187567059 : Int) * 364899035675442511161361 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G031082P03LogY ^ 2) * q11EdgeS004G031082P03LogH5) = N3.frac (268172119653187567059) (364899035675442511161361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (364899035675442511161361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3284091321078982600452249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 364899035675442511161361 + (268172119653187567059 : Int) * 9) * (3284091321078982600452249 : Int) = (367312584752321199264892 : Int) * 9 * 364899035675442511161361 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G031082P03LogY ^ 2) * q11EdgeS004G031082P03LogH5)) = N3.frac (367312584752321199264892) (3284091321078982600452249) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3284091321078982600452249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3284091321078982600452249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (367312584752321199264892 : Int) * 3284091321078982600452249 = (367312584752321199264892 : Int) * 3284091321078982600452249 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G031082P03LogY ^ 2) * q11EdgeS004G031082P03LogH5)) = q11EdgeS004G031082P03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G031082P03LogY ^ 2) 4 1 q11EdgeS004G031082P03LogH5 q11EdgeS004G031082P03LogH4 q11EdgeS004G031082P03LogH5_exact hBridge32
theorem q11EdgeS004G031082P03LogH3_exact : hsum (q11EdgeS004G031082P03LogY ^ 2) 3 3 = q11EdgeS004G031082P03LogH3 := by
  have hBridge1 : q11EdgeS004G031082P03LogY = N3.frac (54312920343) (604068734231) := rfl
  have hInt2 : (604068734231 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (604068734231 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (364899035675442511161361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (54312920343 : Int) * (54312920343 : Int) * (364899035675442511161361 : Int) = (2949893316185063237649 : Int) * 604068734231 * 604068734231 := rfl
  have hBridge6 : (q11EdgeS004G031082P03LogY * q11EdgeS004G031082P03LogY) = N3.frac (2949893316185063237649) (364899035675442511161361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G031082P03LogY ^ 2) = (q11EdgeS004G031082P03LogY * q11EdgeS004G031082P03LogY) := pow_two q11EdgeS004G031082P03LogY
  have hBridge8 : (q11EdgeS004G031082P03LogY ^ 2) = N3.frac (2949893316185063237649) (364899035675442511161361) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G031082P03LogH3 = N3.frac (133994054078087946846795154932030910143878064805) (932059143658075065484161115800646953426855606247) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G031082P03LogH4 = N3.frac (367312584752321199264892) (3284091321078982600452249) := rfl
  have hInt19 : (364899035675442511161361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3284091321078982600452249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (133151306236867866497737302257235279060979372321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2949893316185063237649 : Int) * (367312584752321199264892 : Int) * (133151306236867866497737302257235279060979372321 : Int) = (120392548745725764151121810685090154699813212 : Int) * 364899035675442511161361 * 3284091321078982600452249 := rfl
  have hBridge23 : ((q11EdgeS004G031082P03LogY ^ 2) * q11EdgeS004G031082P03LogH4) = N3.frac (120392548745725764151121810685090154699813212) (133151306236867866497737302257235279060979372321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (133151306236867866497737302257235279060979372321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (932059143658075065484161115800646953426855606247 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 133151306236867866497737302257235279060979372321 + (120392548745725764151121810685090154699813212 : Int) * 7) * (932059143658075065484161115800646953426855606247 : Int) = (133994054078087946846795154932030910143878064805 : Int) * 7 * 133151306236867866497737302257235279060979372321 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G031082P03LogY ^ 2) * q11EdgeS004G031082P03LogH4)) = N3.frac (133994054078087946846795154932030910143878064805) (932059143658075065484161115800646953426855606247) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (932059143658075065484161115800646953426855606247 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (932059143658075065484161115800646953426855606247 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (133994054078087946846795154932030910143878064805 : Int) * 932059143658075065484161115800646953426855606247 = (133994054078087946846795154932030910143878064805 : Int) * 932059143658075065484161115800646953426855606247 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G031082P03LogY ^ 2) * q11EdgeS004G031082P03LogH4)) = q11EdgeS004G031082P03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G031082P03LogY ^ 2) 3 2 q11EdgeS004G031082P03LogH4 q11EdgeS004G031082P03LogH3 q11EdgeS004G031082P03LogH4_exact hBridge32
theorem q11EdgeS004G031082P03LogH2_exact : hsum (q11EdgeS004G031082P03LogY ^ 2) 2 4 = q11EdgeS004G031082P03LogH2 := by
  have hBridge1 : q11EdgeS004G031082P03LogY = N3.frac (54312920343) (604068734231) := rfl
  have hInt2 : (604068734231 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (604068734231 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (364899035675442511161361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (54312920343 : Int) * (54312920343 : Int) * (364899035675442511161361 : Int) = (2949893316185063237649 : Int) * 604068734231 * 604068734231 := rfl
  have hBridge6 : (q11EdgeS004G031082P03LogY * q11EdgeS004G031082P03LogY) = N3.frac (2949893316185063237649) (364899035675442511161361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G031082P03LogY ^ 2) = (q11EdgeS004G031082P03LogY * q11EdgeS004G031082P03LogY) := pow_two q11EdgeS004G031082P03LogY
  have hBridge8 : (q11EdgeS004G031082P03LogY ^ 2) = N3.frac (2949893316185063237649) (364899035675442511161361) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G031082P03LogH2 = N3.frac (342083823535977787645734794331431257848140182819981143287159243385839392) (1700537413566551649480250710385505955538450146288569351074059068483110835) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G031082P03LogH3 = N3.frac (133994054078087946846795154932030910143878064805) (932059143658075065484161115800646953426855606247) := rfl
  have hInt19 : (364899035675442511161361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (932059143658075065484161115800646953426855606247 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (340107482713310329896050142077101191107690029257713870214811813696622167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2949893316185063237649 : Int) * (133994054078087946846795154932030910143878064805 : Int) * (340107482713310329896050142077101191107690029257713870214811813696622167 : Int) = (395268164533491549936930450866013348090030712453454614469485937843445 : Int) * 364899035675442511161361 * 932059143658075065484161115800646953426855606247 := rfl
  have hBridge23 : ((q11EdgeS004G031082P03LogY ^ 2) * q11EdgeS004G031082P03LogH3) = N3.frac (395268164533491549936930450866013348090030712453454614469485937843445) (340107482713310329896050142077101191107690029257713870214811813696622167) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (340107482713310329896050142077101191107690029257713870214811813696622167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1700537413566551649480250710385505955538450146288569351074059068483110835 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 340107482713310329896050142077101191107690029257713870214811813696622167 + (395268164533491549936930450866013348090030712453454614469485937843445 : Int) * 5) * (1700537413566551649480250710385505955538450146288569351074059068483110835 : Int) = (342083823535977787645734794331431257848140182819981143287159243385839392 : Int) * 5 * 340107482713310329896050142077101191107690029257713870214811813696622167 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G031082P03LogY ^ 2) * q11EdgeS004G031082P03LogH3)) = N3.frac (342083823535977787645734794331431257848140182819981143287159243385839392) (1700537413566551649480250710385505955538450146288569351074059068483110835) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1700537413566551649480250710385505955538450146288569351074059068483110835 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1700537413566551649480250710385505955538450146288569351074059068483110835 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (342083823535977787645734794331431257848140182819981143287159243385839392 : Int) * 1700537413566551649480250710385505955538450146288569351074059068483110835 = (342083823535977787645734794331431257848140182819981143287159243385839392 : Int) * 1700537413566551649480250710385505955538450146288569351074059068483110835 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G031082P03LogY ^ 2) * q11EdgeS004G031082P03LogH3)) = q11EdgeS004G031082P03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G031082P03LogY ^ 2) 2 3 q11EdgeS004G031082P03LogH3 q11EdgeS004G031082P03LogH2 q11EdgeS004G031082P03LogH3_exact hBridge32
theorem q11EdgeS004G031082P03LogH1_exact : hsum (q11EdgeS004G031082P03LogY ^ 2) 1 5 = q11EdgeS004G031082P03LogH1 := by
  have hBridge1 : q11EdgeS004G031082P03LogY = N3.frac (54312920343) (604068734231) := rfl
  have hInt2 : (604068734231 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (604068734231 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (364899035675442511161361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (54312920343 : Int) * (54312920343 : Int) * (364899035675442511161361 : Int) = (2949893316185063237649 : Int) * 604068734231 * 604068734231 := rfl
  have hBridge6 : (q11EdgeS004G031082P03LogY * q11EdgeS004G031082P03LogY) = N3.frac (2949893316185063237649) (364899035675442511161361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G031082P03LogY ^ 2) = (q11EdgeS004G031082P03LogY * q11EdgeS004G031082P03LogY) := pow_two q11EdgeS004G031082P03LogY
  have hBridge8 : (q11EdgeS004G031082P03LogY ^ 2) = N3.frac (2949893316185063237649) (364899035675442511161361) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G031082P03LogH1 = N3.frac (623551794694317300619933878151951101498948880476987951393112964158850966037616187329619057454659) (1861573387021337598348717795313140979820508057807505614259826504294576702180276441499629797339305) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G031082P03LogH2 = N3.frac (342083823535977787645734794331431257848140182819981143287159243385839392) (1700537413566551649480250710385505955538450146288569351074059068483110835) := rfl
  have hInt19 : (364899035675442511161361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1700537413566551649480250710385505955538450146288569351074059068483110835 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (620524462340445866116239265104380326606836019269168538086608834764858900726758813833209932446435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2949893316185063237649 : Int) * (342083823535977787645734794331431257848140182819981143287159243385839392 : Int) * (620524462340445866116239265104380326606836019269168538086608834764858900726758813833209932446435 : Int) = (1009110784623811501231537682523591630704287069273137768834709797997355103619124498803041669408 : Int) * 364899035675442511161361 * 1700537413566551649480250710385505955538450146288569351074059068483110835 := rfl
  have hBridge23 : ((q11EdgeS004G031082P03LogY ^ 2) * q11EdgeS004G031082P03LogH2) = N3.frac (1009110784623811501231537682523591630704287069273137768834709797997355103619124498803041669408) (620524462340445866116239265104380326606836019269168538086608834764858900726758813833209932446435) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (620524462340445866116239265104380326606836019269168538086608834764858900726758813833209932446435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1861573387021337598348717795313140979820508057807505614259826504294576702180276441499629797339305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 620524462340445866116239265104380326606836019269168538086608834764858900726758813833209932446435 + (1009110784623811501231537682523591630704287069273137768834709797997355103619124498803041669408 : Int) * 3) * (1861573387021337598348717795313140979820508057807505614259826504294576702180276441499629797339305 : Int) = (623551794694317300619933878151951101498948880476987951393112964158850966037616187329619057454659 : Int) * 3 * 620524462340445866116239265104380326606836019269168538086608834764858900726758813833209932446435 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G031082P03LogY ^ 2) * q11EdgeS004G031082P03LogH2)) = N3.frac (623551794694317300619933878151951101498948880476987951393112964158850966037616187329619057454659) (1861573387021337598348717795313140979820508057807505614259826504294576702180276441499629797339305) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1861573387021337598348717795313140979820508057807505614259826504294576702180276441499629797339305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1861573387021337598348717795313140979820508057807505614259826504294576702180276441499629797339305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (623551794694317300619933878151951101498948880476987951393112964158850966037616187329619057454659 : Int) * 1861573387021337598348717795313140979820508057807505614259826504294576702180276441499629797339305 = (623551794694317300619933878151951101498948880476987951393112964158850966037616187329619057454659 : Int) * 1861573387021337598348717795313140979820508057807505614259826504294576702180276441499629797339305 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G031082P03LogY ^ 2) * q11EdgeS004G031082P03LogH2)) = q11EdgeS004G031082P03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G031082P03LogY ^ 2) 1 4 q11EdgeS004G031082P03LogH2 q11EdgeS004G031082P03LogH1 q11EdgeS004G031082P03LogH2_exact hBridge32
theorem q11EdgeS004G031082P03LogH0_exact : hsum (q11EdgeS004G031082P03LogY ^ 2) 0 6 = q11EdgeS004G031082P03LogH0 := by
  have hBridge1 : q11EdgeS004G031082P03LogY = N3.frac (54312920343) (604068734231) := rfl
  have hInt2 : (604068734231 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (604068734231 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (364899035675442511161361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (54312920343 : Int) * (54312920343 : Int) * (364899035675442511161361 : Int) = (2949893316185063237649 : Int) * 604068734231 * 604068734231 := rfl
  have hBridge6 : (q11EdgeS004G031082P03LogY * q11EdgeS004G031082P03LogY) = N3.frac (2949893316185063237649) (364899035675442511161361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G031082P03LogY ^ 2) = (q11EdgeS004G031082P03LogY * q11EdgeS004G031082P03LogY) := pow_two q11EdgeS004G031082P03LogY
  have hBridge8 : (q11EdgeS004G031082P03LogY ^ 2) = N3.frac (2949893316185063237649) (364899035675442511161361) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G031082P03LogH0 = N3.frac (227041915011539128223255672937015653948095659333115174950987723427258481206262948249987597068761684661421222288960616932) (226428777921051139095839046102536707953099096793390349302181559380881976088908768499557050489174701610926017307774198035) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G031082P03LogH1 = N3.frac (623551794694317300619933878151951101498948880476987951393112964158850966037616187329619057454659) (1861573387021337598348717795313140979820508057807505614259826504294576702180276441499629797339305) := rfl
  have hInt19 : (364899035675442511161361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1861573387021337598348717795313140979820508057807505614259826504294576702180276441499629797339305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (226428777921051139095839046102536707953099096793390349302181559380881976088908768499557050489174701610926017307774198035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2949893316185063237649 : Int) * (623551794694317300619933878151951101498948880476987951393112964158850966037616187329619057454659 : Int) * (226428777921051139095839046102536707953099096793390349302181559380881976088908768499557050489174701610926017307774198035 : Int) = (613137090487989127416626834478945994996562539724825648806164046376505117354179750430546579586983050495204981186418897 : Int) * 364899035675442511161361 * 1861573387021337598348717795313140979820508057807505614259826504294576702180276441499629797339305 := rfl
  have hBridge23 : ((q11EdgeS004G031082P03LogY ^ 2) * q11EdgeS004G031082P03LogH1) = N3.frac (613137090487989127416626834478945994996562539724825648806164046376505117354179750430546579586983050495204981186418897) (226428777921051139095839046102536707953099096793390349302181559380881976088908768499557050489174701610926017307774198035) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (226428777921051139095839046102536707953099096793390349302181559380881976088908768499557050489174701610926017307774198035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (226428777921051139095839046102536707953099096793390349302181559380881976088908768499557050489174701610926017307774198035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 226428777921051139095839046102536707953099096793390349302181559380881976088908768499557050489174701610926017307774198035 + (613137090487989127416626834478945994996562539724825648806164046376505117354179750430546579586983050495204981186418897 : Int) * 1) * (226428777921051139095839046102536707953099096793390349302181559380881976088908768499557050489174701610926017307774198035 : Int) = (227041915011539128223255672937015653948095659333115174950987723427258481206262948249987597068761684661421222288960616932 : Int) * 1 * 226428777921051139095839046102536707953099096793390349302181559380881976088908768499557050489174701610926017307774198035 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G031082P03LogY ^ 2) * q11EdgeS004G031082P03LogH1)) = N3.frac (227041915011539128223255672937015653948095659333115174950987723427258481206262948249987597068761684661421222288960616932) (226428777921051139095839046102536707953099096793390349302181559380881976088908768499557050489174701610926017307774198035) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (226428777921051139095839046102536707953099096793390349302181559380881976088908768499557050489174701610926017307774198035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (226428777921051139095839046102536707953099096793390349302181559380881976088908768499557050489174701610926017307774198035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (227041915011539128223255672937015653948095659333115174950987723427258481206262948249987597068761684661421222288960616932 : Int) * 226428777921051139095839046102536707953099096793390349302181559380881976088908768499557050489174701610926017307774198035 = (227041915011539128223255672937015653948095659333115174950987723427258481206262948249987597068761684661421222288960616932 : Int) * 226428777921051139095839046102536707953099096793390349302181559380881976088908768499557050489174701610926017307774198035 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G031082P03LogY ^ 2) * q11EdgeS004G031082P03LogH1)) = q11EdgeS004G031082P03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G031082P03LogY ^ 2) 0 5 q11EdgeS004G031082P03LogH1 q11EdgeS004G031082P03LogH0 q11EdgeS004G031082P03LogH1_exact hBridge32
theorem q11EdgeS004G031082P03LogP0_exact : (q11EdgeS004G031082P03LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G031082P03LogP0 := by
  have hBridge1 : q11EdgeS004G031082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G031082P03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G031082P03LogP1_exact : (q11EdgeS004G031082P03LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G031082P03LogP1 := by
  have hBridge1 : q11EdgeS004G031082P03LogP1 = N3.frac (2949893316185063237649) (364899035675442511161361) := rfl
  have hBridge2 : q11EdgeS004G031082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G031082P03LogY = N3.frac (54312920343) (604068734231) := rfl
  have hInt4 : (604068734231 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (604068734231 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (364899035675442511161361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (54312920343 : Int) * (54312920343 : Int) * (364899035675442511161361 : Int) = (2949893316185063237649 : Int) * 604068734231 * 604068734231 := rfl
  have hBridge8 : (q11EdgeS004G031082P03LogY * q11EdgeS004G031082P03LogY) = N3.frac (2949893316185063237649) (364899035675442511161361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G031082P03LogY ^ 2) = (q11EdgeS004G031082P03LogY * q11EdgeS004G031082P03LogY) := pow_two q11EdgeS004G031082P03LogY
  have hBridge10 : (q11EdgeS004G031082P03LogY ^ 2) = N3.frac (2949893316185063237649) (364899035675442511161361) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (364899035675442511161361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (364899035675442511161361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (2949893316185063237649 : Int) * (364899035675442511161361 : Int) = (2949893316185063237649 : Int) * 1 * 364899035675442511161361 := rfl
  have hBridge15 : (q11EdgeS004G031082P03LogP0 * (q11EdgeS004G031082P03LogY ^ 2)) = N3.frac (2949893316185063237649) (364899035675442511161361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (364899035675442511161361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (364899035675442511161361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2949893316185063237649 : Int) * 364899035675442511161361 = (2949893316185063237649 : Int) * 364899035675442511161361 := rfl
  have hBridge19 : (q11EdgeS004G031082P03LogP0 * (q11EdgeS004G031082P03LogY ^ 2)) = q11EdgeS004G031082P03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G031082P03LogY ^ 2) 0 q11EdgeS004G031082P03LogP0 q11EdgeS004G031082P03LogP1 q11EdgeS004G031082P03LogP0_exact hBridge19
theorem q11EdgeS004G031082P03LogP2_exact : (q11EdgeS004G031082P03LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G031082P03LogP2 := by
  have hBridge1 : q11EdgeS004G031082P03LogP2 = N3.frac (8701870576873309471590457710097130251047201) (133151306236867866497737302257235279060979372321) := rfl
  have hBridge2 : q11EdgeS004G031082P03LogP1 = N3.frac (2949893316185063237649) (364899035675442511161361) := rfl
  have hBridge3 : q11EdgeS004G031082P03LogY = N3.frac (54312920343) (604068734231) := rfl
  have hInt4 : (604068734231 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (604068734231 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (364899035675442511161361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (54312920343 : Int) * (54312920343 : Int) * (364899035675442511161361 : Int) = (2949893316185063237649 : Int) * 604068734231 * 604068734231 := rfl
  have hBridge8 : (q11EdgeS004G031082P03LogY * q11EdgeS004G031082P03LogY) = N3.frac (2949893316185063237649) (364899035675442511161361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G031082P03LogY ^ 2) = (q11EdgeS004G031082P03LogY * q11EdgeS004G031082P03LogY) := pow_two q11EdgeS004G031082P03LogY
  have hBridge10 : (q11EdgeS004G031082P03LogY ^ 2) = N3.frac (2949893316185063237649) (364899035675442511161361) := hBridge9.trans hBridge8
  have hInt11 : (364899035675442511161361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (364899035675442511161361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (133151306236867866497737302257235279060979372321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2949893316185063237649 : Int) * (2949893316185063237649 : Int) * (133151306236867866497737302257235279060979372321 : Int) = (8701870576873309471590457710097130251047201 : Int) * 364899035675442511161361 * 364899035675442511161361 := rfl
  have hBridge15 : (q11EdgeS004G031082P03LogP1 * (q11EdgeS004G031082P03LogY ^ 2)) = N3.frac (8701870576873309471590457710097130251047201) (133151306236867866497737302257235279060979372321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (133151306236867866497737302257235279060979372321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (133151306236867866497737302257235279060979372321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8701870576873309471590457710097130251047201 : Int) * 133151306236867866497737302257235279060979372321 = (8701870576873309471590457710097130251047201 : Int) * 133151306236867866497737302257235279060979372321 := rfl
  have hBridge19 : (q11EdgeS004G031082P03LogP1 * (q11EdgeS004G031082P03LogY ^ 2)) = q11EdgeS004G031082P03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G031082P03LogY ^ 2) 1 q11EdgeS004G031082P03LogP1 q11EdgeS004G031082P03LogP2 q11EdgeS004G031082P03LogP1_exact hBridge19
theorem q11EdgeS004G031082P03LogP3_exact : (q11EdgeS004G031082P03LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G031082P03LogP3 := by
  have hBridge1 : q11EdgeS004G031082P03LogP3 = N3.frac (25669589853026036131602929082502257727549929792930971189779270449) (48586783244758618556578591725300170158241432751101981459258830528088881) := rfl
  have hBridge2 : q11EdgeS004G031082P03LogP2 = N3.frac (8701870576873309471590457710097130251047201) (133151306236867866497737302257235279060979372321) := rfl
  have hBridge3 : q11EdgeS004G031082P03LogY = N3.frac (54312920343) (604068734231) := rfl
  have hInt4 : (604068734231 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (604068734231 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (364899035675442511161361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (54312920343 : Int) * (54312920343 : Int) * (364899035675442511161361 : Int) = (2949893316185063237649 : Int) * 604068734231 * 604068734231 := rfl
  have hBridge8 : (q11EdgeS004G031082P03LogY * q11EdgeS004G031082P03LogY) = N3.frac (2949893316185063237649) (364899035675442511161361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G031082P03LogY ^ 2) = (q11EdgeS004G031082P03LogY * q11EdgeS004G031082P03LogY) := pow_two q11EdgeS004G031082P03LogY
  have hBridge10 : (q11EdgeS004G031082P03LogY ^ 2) = N3.frac (2949893316185063237649) (364899035675442511161361) := hBridge9.trans hBridge8
  have hInt11 : (133151306236867866497737302257235279060979372321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (364899035675442511161361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (48586783244758618556578591725300170158241432751101981459258830528088881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8701870576873309471590457710097130251047201 : Int) * (2949893316185063237649 : Int) * (48586783244758618556578591725300170158241432751101981459258830528088881 : Int) = (25669589853026036131602929082502257727549929792930971189779270449 : Int) * 133151306236867866497737302257235279060979372321 * 364899035675442511161361 := rfl
  have hBridge15 : (q11EdgeS004G031082P03LogP2 * (q11EdgeS004G031082P03LogY ^ 2)) = N3.frac (25669589853026036131602929082502257727549929792930971189779270449) (48586783244758618556578591725300170158241432751101981459258830528088881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (48586783244758618556578591725300170158241432751101981459258830528088881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (48586783244758618556578591725300170158241432751101981459258830528088881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (25669589853026036131602929082502257727549929792930971189779270449 : Int) * 48586783244758618556578591725300170158241432751101981459258830528088881 = (25669589853026036131602929082502257727549929792930971189779270449 : Int) * 48586783244758618556578591725300170158241432751101981459258830528088881 := rfl
  have hBridge19 : (q11EdgeS004G031082P03LogP2 * (q11EdgeS004G031082P03LogY ^ 2)) = q11EdgeS004G031082P03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G031082P03LogY ^ 2) 2 q11EdgeS004G031082P03LogP2 q11EdgeS004G031082P03LogP3 q11EdgeS004G031082P03LogP2_exact hBridge19
theorem q11EdgeS004G031082P03LogP4_exact : (q11EdgeS004G031082P03LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G031082P03LogP4 := by
  have hBridge1 : q11EdgeS004G031082P03LogP4 = N3.frac (75722551536653423765912893172902716129508495801848955313900887094407912290957129934401) (17729270352584167603321121860125152188766743407690529659617395278995968592193108966663140927041) := rfl
  have hBridge2 : q11EdgeS004G031082P03LogP3 = N3.frac (25669589853026036131602929082502257727549929792930971189779270449) (48586783244758618556578591725300170158241432751101981459258830528088881) := rfl
  have hBridge3 : q11EdgeS004G031082P03LogY = N3.frac (54312920343) (604068734231) := rfl
  have hInt4 : (604068734231 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (604068734231 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (364899035675442511161361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (54312920343 : Int) * (54312920343 : Int) * (364899035675442511161361 : Int) = (2949893316185063237649 : Int) * 604068734231 * 604068734231 := rfl
  have hBridge8 : (q11EdgeS004G031082P03LogY * q11EdgeS004G031082P03LogY) = N3.frac (2949893316185063237649) (364899035675442511161361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G031082P03LogY ^ 2) = (q11EdgeS004G031082P03LogY * q11EdgeS004G031082P03LogY) := pow_two q11EdgeS004G031082P03LogY
  have hBridge10 : (q11EdgeS004G031082P03LogY ^ 2) = N3.frac (2949893316185063237649) (364899035675442511161361) := hBridge9.trans hBridge8
  have hInt11 : (48586783244758618556578591725300170158241432751101981459258830528088881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (364899035675442511161361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (17729270352584167603321121860125152188766743407690529659617395278995968592193108966663140927041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (25669589853026036131602929082502257727549929792930971189779270449 : Int) * (2949893316185063237649 : Int) * (17729270352584167603321121860125152188766743407690529659617395278995968592193108966663140927041 : Int) = (75722551536653423765912893172902716129508495801848955313900887094407912290957129934401 : Int) * 48586783244758618556578591725300170158241432751101981459258830528088881 * 364899035675442511161361 := rfl
  have hBridge15 : (q11EdgeS004G031082P03LogP3 * (q11EdgeS004G031082P03LogY ^ 2)) = N3.frac (75722551536653423765912893172902716129508495801848955313900887094407912290957129934401) (17729270352584167603321121860125152188766743407690529659617395278995968592193108966663140927041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (17729270352584167603321121860125152188766743407690529659617395278995968592193108966663140927041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (17729270352584167603321121860125152188766743407690529659617395278995968592193108966663140927041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (75722551536653423765912893172902716129508495801848955313900887094407912290957129934401 : Int) * 17729270352584167603321121860125152188766743407690529659617395278995968592193108966663140927041 = (75722551536653423765912893172902716129508495801848955313900887094407912290957129934401 : Int) * 17729270352584167603321121860125152188766743407690529659617395278995968592193108966663140927041 := rfl
  have hBridge19 : (q11EdgeS004G031082P03LogP3 * (q11EdgeS004G031082P03LogY ^ 2)) = q11EdgeS004G031082P03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G031082P03LogY ^ 2) 3 q11EdgeS004G031082P03LogP3 q11EdgeS004G031082P03LogP4 q11EdgeS004G031082P03LogP3_exact hBridge19
theorem q11EdgeS004G031082P03LogP5_exact : (q11EdgeS004G031082P03LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G031082P03LogP5 := by
  have hBridge1 : q11EdgeS004G031082P03LogP5 = N3.frac (223373448662452924325998334905508396923372547133321109942201000757123382706193013407280375734437024043463249) (6469393654887175402738258460072477370088545622668295694348044553739485031111679099987344299690705760312171923079262801) := rfl
  have hBridge2 : q11EdgeS004G031082P03LogP4 = N3.frac (75722551536653423765912893172902716129508495801848955313900887094407912290957129934401) (17729270352584167603321121860125152188766743407690529659617395278995968592193108966663140927041) := rfl
  have hBridge3 : q11EdgeS004G031082P03LogY = N3.frac (54312920343) (604068734231) := rfl
  have hInt4 : (604068734231 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (604068734231 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (364899035675442511161361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (54312920343 : Int) * (54312920343 : Int) * (364899035675442511161361 : Int) = (2949893316185063237649 : Int) * 604068734231 * 604068734231 := rfl
  have hBridge8 : (q11EdgeS004G031082P03LogY * q11EdgeS004G031082P03LogY) = N3.frac (2949893316185063237649) (364899035675442511161361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G031082P03LogY ^ 2) = (q11EdgeS004G031082P03LogY * q11EdgeS004G031082P03LogY) := pow_two q11EdgeS004G031082P03LogY
  have hBridge10 : (q11EdgeS004G031082P03LogY ^ 2) = N3.frac (2949893316185063237649) (364899035675442511161361) := hBridge9.trans hBridge8
  have hInt11 : (17729270352584167603321121860125152188766743407690529659617395278995968592193108966663140927041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (364899035675442511161361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6469393654887175402738258460072477370088545622668295694348044553739485031111679099987344299690705760312171923079262801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (75722551536653423765912893172902716129508495801848955313900887094407912290957129934401 : Int) * (2949893316185063237649 : Int) * (6469393654887175402738258460072477370088545622668295694348044553739485031111679099987344299690705760312171923079262801 : Int) = (223373448662452924325998334905508396923372547133321109942201000757123382706193013407280375734437024043463249 : Int) * 17729270352584167603321121860125152188766743407690529659617395278995968592193108966663140927041 * 364899035675442511161361 := rfl
  have hBridge15 : (q11EdgeS004G031082P03LogP4 * (q11EdgeS004G031082P03LogY ^ 2)) = N3.frac (223373448662452924325998334905508396923372547133321109942201000757123382706193013407280375734437024043463249) (6469393654887175402738258460072477370088545622668295694348044553739485031111679099987344299690705760312171923079262801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6469393654887175402738258460072477370088545622668295694348044553739485031111679099987344299690705760312171923079262801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (6469393654887175402738258460072477370088545622668295694348044553739485031111679099987344299690705760312171923079262801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (223373448662452924325998334905508396923372547133321109942201000757123382706193013407280375734437024043463249 : Int) * 6469393654887175402738258460072477370088545622668295694348044553739485031111679099987344299690705760312171923079262801 = (223373448662452924325998334905508396923372547133321109942201000757123382706193013407280375734437024043463249 : Int) * 6469393654887175402738258460072477370088545622668295694348044553739485031111679099987344299690705760312171923079262801 := rfl
  have hBridge19 : (q11EdgeS004G031082P03LogP4 * (q11EdgeS004G031082P03LogY ^ 2)) = q11EdgeS004G031082P03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G031082P03LogY ^ 2) 4 q11EdgeS004G031082P03LogP4 q11EdgeS004G031082P03LogP5 q11EdgeS004G031082P03LogP4_exact hBridge19
theorem q11EdgeS004G031082P03LogP6_exact : (q11EdgeS004G031082P03LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G031082P03LogP6 := by
  have hBridge1 : q11EdgeS004G031082P03LogP6 = N3.frac (658927843222577235248212519882705954667928033385474017232896136717811206489549915559405740501239339650059663610523450154684661601) (2360675506073156834283295874930248102604243642484173792590246385896854312102963707311993143996772883664537519135526744374385527016326235832161) := rfl
  have hBridge2 : q11EdgeS004G031082P03LogP5 = N3.frac (223373448662452924325998334905508396923372547133321109942201000757123382706193013407280375734437024043463249) (6469393654887175402738258460072477370088545622668295694348044553739485031111679099987344299690705760312171923079262801) := rfl
  have hBridge3 : q11EdgeS004G031082P03LogY = N3.frac (54312920343) (604068734231) := rfl
  have hInt4 : (604068734231 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (604068734231 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (364899035675442511161361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (54312920343 : Int) * (54312920343 : Int) * (364899035675442511161361 : Int) = (2949893316185063237649 : Int) * 604068734231 * 604068734231 := rfl
  have hBridge8 : (q11EdgeS004G031082P03LogY * q11EdgeS004G031082P03LogY) = N3.frac (2949893316185063237649) (364899035675442511161361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G031082P03LogY ^ 2) = (q11EdgeS004G031082P03LogY * q11EdgeS004G031082P03LogY) := pow_two q11EdgeS004G031082P03LogY
  have hBridge10 : (q11EdgeS004G031082P03LogY ^ 2) = N3.frac (2949893316185063237649) (364899035675442511161361) := hBridge9.trans hBridge8
  have hInt11 : (6469393654887175402738258460072477370088545622668295694348044553739485031111679099987344299690705760312171923079262801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (364899035675442511161361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2360675506073156834283295874930248102604243642484173792590246385896854312102963707311993143996772883664537519135526744374385527016326235832161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (223373448662452924325998334905508396923372547133321109942201000757123382706193013407280375734437024043463249 : Int) * (2949893316185063237649 : Int) * (2360675506073156834283295874930248102604243642484173792590246385896854312102963707311993143996772883664537519135526744374385527016326235832161 : Int) = (658927843222577235248212519882705954667928033385474017232896136717811206489549915559405740501239339650059663610523450154684661601 : Int) * 6469393654887175402738258460072477370088545622668295694348044553739485031111679099987344299690705760312171923079262801 * 364899035675442511161361 := rfl
  have hBridge15 : (q11EdgeS004G031082P03LogP5 * (q11EdgeS004G031082P03LogY ^ 2)) = N3.frac (658927843222577235248212519882705954667928033385474017232896136717811206489549915559405740501239339650059663610523450154684661601) (2360675506073156834283295874930248102604243642484173792590246385896854312102963707311993143996772883664537519135526744374385527016326235832161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2360675506073156834283295874930248102604243642484173792590246385896854312102963707311993143996772883664537519135526744374385527016326235832161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2360675506073156834283295874930248102604243642484173792590246385896854312102963707311993143996772883664537519135526744374385527016326235832161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (658927843222577235248212519882705954667928033385474017232896136717811206489549915559405740501239339650059663610523450154684661601 : Int) * 2360675506073156834283295874930248102604243642484173792590246385896854312102963707311993143996772883664537519135526744374385527016326235832161 = (658927843222577235248212519882705954667928033385474017232896136717811206489549915559405740501239339650059663610523450154684661601 : Int) * 2360675506073156834283295874930248102604243642484173792590246385896854312102963707311993143996772883664537519135526744374385527016326235832161 := rfl
  have hBridge19 : (q11EdgeS004G031082P03LogP5 * (q11EdgeS004G031082P03LogY ^ 2)) = q11EdgeS004G031082P03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G031082P03LogY ^ 2) 5 q11EdgeS004G031082P03LogP5 q11EdgeS004G031082P03LogP6 q11EdgeS004G031082P03LogP5_exact hBridge19
def q11EdgeS004G031082P03LogPositive : QI := ⟨((960376964585 : Rat) / 1099511627776), ((480188482293 : Rat) / 549755813888)⟩
theorem q11EdgeS004G031082P03LogPositive_exact : logPos q11EdgeS004G031082P03LogArgument q11EdgeS004G031082P03LogK = q11EdgeS004G031082P03LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G031082P03LogArgument q11EdgeS004G031082P03LogK q11EdgeS004G031082P03LogDown q11EdgeS004G031082P03LogUp q11EdgeS004G031082P03LogY q11EdgeS004G031082P03LogH0 q11EdgeS004G031082P03LogP6 q11EdgeS004G031082P03LogPositive
    q11EdgeS004G031082P03LogDown_exact q11EdgeS004G031082P03LogUp_exact q11EdgeS004G031082P03LogY_exact q11EdgeS004G031082P03LogH0_exact q11EdgeS004G031082P03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G031082P03LogDown = N3.frac (329190827287) (274877906944) := rfl
  have hBridge5 : q11EdgeS004G031082P03LogUp = N3.frac (1316763309149) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G031082P03LogY = N3.frac (54312920343) (604068734231) := rfl
  have hBridge7 : q11EdgeS004G031082P03LogH0 = N3.frac (227041915011539128223255672937015653948095659333115174950987723427258481206262948249987597068761684661421222288960616932) (226428777921051139095839046102536707953099096793390349302181559380881976088908768499557050489174701610926017307774198035) := rfl
  have hBridge8 : q11EdgeS004G031082P03LogP6 = N3.frac (658927843222577235248212519882705954667928033385474017232896136717811206489549915559405740501239339650059663610523450154684661601) (2360675506073156834283295874930248102604243642484173792590246385896854312102963707311993143996772883664537519135526744374385527016326235832161) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (329190827287 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 329190827286 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G031082P03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (604068734231 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 604068734230 rfl
  have hInt15 : (0 : Int) * 604068734231 ≤ (54312920343 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 54312920343 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS004G031082P03LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (604068734231 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (226428777921051139095839046102536707953099096793390349302181559380881976088908768499557050489174701610926017307774198035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (136778545272241561242644210378065803011442282313692659230059768702159139316429127705564432573167521369939195914893158162963577436085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (54312920343 : Int) * (227041915011539128223255672937015653948095659333115174950987723427258481206262948249987597068761684661421222288960616932 : Int) * (136778545272241561242644210378065803011442282313692659230059768702159139316429127705564432573167521369939195914893158162963577436085 : Int) = (12331309444543900597017348484350992069026973001903548999157505151675604844626922061013907610333633672666255771350014115691853047676 : Int) * 604068734231 * 226428777921051139095839046102536707953099096793390349302181559380881976088908768499557050489174701610926017307774198035 := rfl
  have hBridge21 : (q11EdgeS004G031082P03LogY * q11EdgeS004G031082P03LogH0) = N3.frac (12331309444543900597017348484350992069026973001903548999157505151675604844626922061013907610333633672666255771350014115691853047676) (136778545272241561242644210378065803011442282313692659230059768702159139316429127705564432573167521369939195914893158162963577436085) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (136778545272241561242644210378065803011442282313692659230059768702159139316429127705564432573167521369939195914893158162963577436085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (136778545272241561242644210378065803011442282313692659230059768702159139316429127705564432573167521369939195914893158162963577436085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (12331309444543900597017348484350992069026973001903548999157505151675604844626922061013907610333633672666255771350014115691853047676 : Int) * (136778545272241561242644210378065803011442282313692659230059768702159139316429127705564432573167521369939195914893158162963577436085 : Int) = (24662618889087801194034696968701984138053946003807097998315010303351209689253844122027815220667267345332511542700028231383706095352 : Int) * 1 * 136778545272241561242644210378065803011442282313692659230059768702159139316429127705564432573167521369939195914893158162963577436085 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS004G031082P03LogY * q11EdgeS004G031082P03LogH0)) = N3.frac (24662618889087801194034696968701984138053946003807097998315010303351209689253844122027815220667267345332511542700028231383706095352) (136778545272241561242644210378065803011442282313692659230059768702159139316429127705564432573167521369939195914893158162963577436085) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (604068734231 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2360675506073156834283295874930248102604243642484173792590246385896854312102963707311993143996772883664537519135526744374385527016326235832161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1426010264883737202171857565235978656754934871844543759339812861165135154036651510419686857899880712184020996006206581817683365283158043350890292231403191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (54312920343 : Int) * (658927843222577235248212519882705954667928033385474017232896136717811206489549915559405740501239339650059663610523450154684661601 : Int) * (1426010264883737202171857565235978656754934871844543759339812861165135154036651510419686857899880712184020996006206581817683365283158043350890292231403191 : Int) = (35788295460732629797201338425524712219170944294121894911266497152746917527379649225700380268260741147191612004875735924784919053819023849143 : Int) * 604068734231 * 2360675506073156834283295874930248102604243642484173792590246385896854312102963707311993143996772883664537519135526744374385527016326235832161 := rfl
  have hBridge31 : (q11EdgeS004G031082P03LogY * q11EdgeS004G031082P03LogP6) = N3.frac (35788295460732629797201338425524712219170944294121894911266497152746917527379649225700380268260741147191612004875735924784919053819023849143) (1426010264883737202171857565235978656754934871844543759339812861165135154036651510419686857899880712184020996006206581817683365283158043350890292231403191) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (604068734231 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (604068734231 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (364899035675442511161361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (54312920343 : Int) * (54312920343 : Int) * (364899035675442511161361 : Int) = (2949893316185063237649 : Int) * 604068734231 * 604068734231 := rfl
  have hBridge36 : (q11EdgeS004G031082P03LogY * q11EdgeS004G031082P03LogY) = N3.frac (2949893316185063237649) (364899035675442511161361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS004G031082P03LogY ^ 2) = (q11EdgeS004G031082P03LogY * q11EdgeS004G031082P03LogY) := pow_two q11EdgeS004G031082P03LogY
  have hBridge38 : (q11EdgeS004G031082P03LogY ^ 2) = N3.frac (2949893316185063237649) (364899035675442511161361) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (364899035675442511161361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (364899035675442511161361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 364899035675442511161361 - (2949893316185063237649 : Int) * 1) * (364899035675442511161361 : Int) = (361949142359257447923712 : Int) * 1 * 364899035675442511161361 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS004G031082P03LogY ^ 2)) = N3.frac (361949142359257447923712) (364899035675442511161361) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (1426010264883737202171857565235978656754934871844543759339812861165135154036651510419686857899880712184020996006206581817683365283158043350890292231403191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (364899035675442511161361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1414482204412420017535398075069934759652935551731497657805553293389796737917290117793827184793436135243379832150671405372616652759223408164917566161027072 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (361949142359257447923712 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (35788295460732629797201338425524712219170944294121894911266497152746917527379649225700380268260741147191612004875735924784919053819023849143 : Int) * 364899035675442511161361 * (1414482204412420017535398075069934759652935551731497657805553293389796737917290117793827184793436135243379832150671405372616652759223408164917566161027072 : Int) = (35788295460732629797201338425524712219170944294121894911266497152746917527379649225700380268260741147191612004875735924784919053819023849143 : Int) * 1426010264883737202171857565235978656754934871844543759339812861165135154036651510419686857899880712184020996006206581817683365283158043350890292231403191 * (361949142359257447923712 : Int) := rfl
  have hBridge49 : ((q11EdgeS004G031082P03LogY * q11EdgeS004G031082P03LogP6) / ((1 : Rat) - (q11EdgeS004G031082P03LogY ^ 2))) = N3.frac (35788295460732629797201338425524712219170944294121894911266497152746917527379649225700380268260741147191612004875735924784919053819023849143) (1414482204412420017535398075069934759652935551731497657805553293389796737917290117793827184793436135243379832150671405372616652759223408164917566161027072) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (1414482204412420017535398075069934759652935551731497657805553293389796737917290117793827184793436135243379832150671405372616652759223408164917566161027072 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (707241102206210008767699037534967379826467775865748828902776646694898368958645058896913592396718067621689916075335702686308326379611704082458783080513536 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (35788295460732629797201338425524712219170944294121894911266497152746917527379649225700380268260741147191612004875735924784919053819023849143 : Int) * (707241102206210008767699037534967379826467775865748828902776646694898368958645058896913592396718067621689916075335702686308326379611704082458783080513536 : Int) = (35788295460732629797201338425524712219170944294121894911266497152746917527379649225700380268260741147191612004875735924784919053819023849143 : Int) * 1 * 1414482204412420017535398075069934759652935551731497657805553293389796737917290117793827184793436135243379832150671405372616652759223408164917566161027072 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS004G031082P03LogY * q11EdgeS004G031082P03LogP6) / ((1 : Rat) - (q11EdgeS004G031082P03LogY ^ 2)))) = N3.frac (35788295460732629797201338425524712219170944294121894911266497152746917527379649225700380268260741147191612004875735924784919053819023849143) (707241102206210008767699037534967379826467775865748828902776646694898368958645058896913592396718067621689916075335702686308326379611704082458783080513536) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge60 : (q11EdgeS004G031082P03LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS004G031082P03LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge61 : (q11EdgeS004G031082P03LogK : Rat) = N3.frac (1) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS004G031082P03LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1316763309149 : Int) * 274877906944 - (329190827287 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge70 : (q11EdgeS004G031082P03LogUp - q11EdgeS004G031082P03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1316763309148 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (329190827287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 274877906944 * (1316763309148 : Int) = (1 : Int) * 1099511627776 * (329190827287 : Int) := rfl
  have hBridge76 : ((q11EdgeS004G031082P03LogUp - q11EdgeS004G031082P03LogDown) / q11EdgeS004G031082P03LogDown) = N3.frac (1) (1316763309148) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (136778545272241561242644210378065803011442282313692659230059768702159139316429127705564432573167521369939195914893158162963577436085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (707241102206210008767699037534967379826467775865748828902776646694898368958645058896913592396718067621689916075335702686308326379611704082458783080513536 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (3536205511031050043838495187674836899132338879328744144513883233474491844793225294484567961983590338108449580376678513431541631898058520412293915402567680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((24662618889087801194034696968701984138053946003807097998315010303351209689253844122027815220667267345332511542700028231383706095352 : Int) * 707241102206210008767699037534967379826467775865748828902776646694898368958645058896913592396718067621689916075335702686308326379611704082458783080513536 - (35788295460732629797201338425524712219170944294121894911266497152746917527379649225700380268260741147191612004875735924784919053819023849143 : Int) * 136778545272241561242644210378065803011442282313692659230059768702159139316429127705564432573167521369939195914893158162963577436085) * (3536205511031050043838495187674836899132338879328744144513883233474491844793225294484567961983590338108449580376678513431541631898058520412293915402567680 : Int) = (637615268231146224669571388361100556979652879111597803545223126485533173319073510756781887321783948380011668697764034707499794560246832180902619958881901 : Int) * 136778545272241561242644210378065803011442282313692659230059768702159139316429127705564432573167521369939195914893158162963577436085 * 707241102206210008767699037534967379826467775865748828902776646694898368958645058896913592396718067621689916075335702686308326379611704082458783080513536 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS004G031082P03LogY * q11EdgeS004G031082P03LogH0)) - ((2 : Rat) * ((q11EdgeS004G031082P03LogY * q11EdgeS004G031082P03LogP6) / ((1 : Rat) - (q11EdgeS004G031082P03LogY ^ 2))))) = N3.frac (637615268231146224669571388361100556979652879111597803545223126485533173319073510756781887321783948380011668697764034707499794560246832180902619958881901) (3536205511031050043838495187674836899132338879328744144513883233474491844793225294484567961983590338108449580376678513431541631898058520412293915402567680) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS004G031082P03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (3536205511031050043838495187674836899132338879328744144513883233474491844793225294484567961983590338108449580376678513431541631898058520412293915402567680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (337238837340455059417581099288448038018449676449655928088558505389641937712976960609871669958457025347561796224277354567674792470746852914075271168000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((637615268231146224669571388361100556979652879111597803545223126485533173319073510756781887321783948380011668697764034707499794560246832180902619958881901 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 3536205511031050043838495187674836899132338879328744144513883233474491844793225294484567961983590338108449580376678513431541631898058520412293915402567680) * (337238837340455059417581099288448038018449676449655928088558505389641937712976960609871669958457025347561796224277354567674792470746852914075271168000000000000000000000 : Int) = (294563879783903040316723120368293963700430875052675572669331209743453226822908219789792575988255419589957868047404244503529363763536864528668601986424005510518987817181 : Int) * 3536205511031050043838495187674836899132338879328744144513883233474491844793225294484567961983590338108449580376678513431541631898058520412293915402567680 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS004G031082P03LogY * q11EdgeS004G031082P03LogH0)) - ((2 : Rat) * ((q11EdgeS004G031082P03LogY * q11EdgeS004G031082P03LogP6) / ((1 : Rat) - (q11EdgeS004G031082P03LogY ^ 2))))) + ((q11EdgeS004G031082P03LogK : Rat) * L2.lo)) = N3.frac (294563879783903040316723120368293963700430875052675572669331209743453226822908219789792575988255419589957868047404244503529363763536864528668601986424005510518987817181) (337238837340455059417581099288448038018449676449655928088558505389641937712976960609871669958457025347561796224277354567674792470746852914075271168000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (136778545272241561242644210378065803011442282313692659230059768702159139316429127705564432573167521369939195914893158162963577436085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (707241102206210008767699037534967379826467775865748828902776646694898368958645058896913592396718067621689916075335702686308326379611704082458783080513536 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3536205511031050043838495187674836899132338879328744144513883233474491844793225294484567961983590338108449580376678513431541631898058520412293915402567680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((24662618889087801194034696968701984138053946003807097998315010303351209689253844122027815220667267345332511542700028231383706095352 : Int) * 707241102206210008767699037534967379826467775865748828902776646694898368958645058896913592396718067621689916075335702686308326379611704082458783080513536 + (35788295460732629797201338425524712219170944294121894911266497152746917527379649225700380268260741147191612004875735924784919053819023849143 : Int) * 136778545272241561242644210378065803011442282313692659230059768702159139316429127705564432573167521369939195914893158162963577436085) * (3536205511031050043838495187674836899132338879328744144513883233474491844793225294484567961983590338108449580376678513431541631898058520412293915402567680 : Int) = (637615268231504107624178714659072570363908126233789512988164345434645838290600979932055683814040952182694276109235950827548551919494681371440810197373331 : Int) * 136778545272241561242644210378065803011442282313692659230059768702159139316429127705564432573167521369939195914893158162963577436085 * 707241102206210008767699037534967379826467775865748828902776646694898368958645058896913592396718067621689916075335702686308326379611704082458783080513536 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS004G031082P03LogY * q11EdgeS004G031082P03LogH0)) + ((2 : Rat) * ((q11EdgeS004G031082P03LogY * q11EdgeS004G031082P03LogP6) / ((1 : Rat) - (q11EdgeS004G031082P03LogY ^ 2))))) = N3.frac (637615268231504107624178714659072570363908126233789512988164345434645838290600979932055683814040952182694276109235950827548551919494681371440810197373331) (3536205511031050043838495187674836899132338879328744144513883233474491844793225294484567961983590338108449580376678513431541631898058520412293915402567680) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (3536205511031050043838495187674836899132338879328744144513883233474491844793225294484567961983590338108449580376678513431541631898058520412293915402567680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1316763309148 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (3536205511031050043838495187674836899132338879328744144513883233474491844793225294484567961983590338108449580376678513431541631898058520412293915402567680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((637615268231504107624178714659072570363908126233789512988164345434645838290600979932055683814040952182694276109235950827548551919494681371440810197373331 : Int) * 1316763309148 + (1 : Int) * 3536205511031050043838495187674836899132338879328744144513883233474491844793225294484567961983590338108449580376678513431541631898058520412293915402567680) * (3536205511031050043838495187674836899132338879328744144513883233474491844793225294484567961983590338108449580376678513431541631898058520412293915402567680 : Int) = (637615268234189636212698636588897201239965435580852932034239358848992714846948855899834293638028183063254512138553756377093708096153351101850632392921491 : Int) * 3536205511031050043838495187674836899132338879328744144513883233474491844793225294484567961983590338108449580376678513431541631898058520412293915402567680 * 1316763309148 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS004G031082P03LogY * q11EdgeS004G031082P03LogH0)) + ((2 : Rat) * ((q11EdgeS004G031082P03LogY * q11EdgeS004G031082P03LogP6) / ((1 : Rat) - (q11EdgeS004G031082P03LogY ^ 2))))) + ((q11EdgeS004G031082P03LogUp - q11EdgeS004G031082P03LogDown) / q11EdgeS004G031082P03LogDown)) = N3.frac (637615268234189636212698636588897201239965435580852932034239358848992714846948855899834293638028183063254512138553756377093708096153351101850632392921491) (3536205511031050043838495187674836899132338879328744144513883233474491844793225294484567961983590338108449580376678513431541631898058520412293915402567680) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS004G031082P03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (3536205511031050043838495187674836899132338879328744144513883233474491844793225294484567961983590338108449580376678513431541631898058520412293915402567680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (337238837340455059417581099288448038018449676449655928088558505389641937712976960609871669958457025347561796224277354567674792470746852914075271168000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((637615268234189636212698636588897201239965435580852932034239358848992714846948855899834293638028183063254512138553756377093708096153351101850632392921491 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 3536205511031050043838495187674836899132338879328744144513883233474491844793225294484567961983590338108449580376678513431541631898058520412293915402567680) * (337238837340455059417581099288448038018449676449655928088558505389641937712976960609871669958457025347561796224277354567674792470746852914075271168000000000000000000000 : Int) = (294563879784193282659353836095034580909307585148742044283038615905981101356789333641008596396984730577213671289398464474967043351500273707820094493017485479582965432099 : Int) * 3536205511031050043838495187674836899132338879328744144513883233474491844793225294484567961983590338108449580376678513431541631898058520412293915402567680 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS004G031082P03LogY * q11EdgeS004G031082P03LogH0)) + ((2 : Rat) * ((q11EdgeS004G031082P03LogY * q11EdgeS004G031082P03LogP6) / ((1 : Rat) - (q11EdgeS004G031082P03LogY ^ 2))))) + ((q11EdgeS004G031082P03LogUp - q11EdgeS004G031082P03LogDown) / q11EdgeS004G031082P03LogDown)) + ((q11EdgeS004G031082P03LogK : Rat) * L2.hi)) = N3.frac (294563879784193282659353836095034580909307585148742044283038615905981101356789333641008596396984730577213671289398464474967043351500273707820094493017485479582965432099) (337238837340455059417581099288448038018449676449655928088558505389641937712976960609871669958457025347561796224277354567674792470746852914075271168000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (337238837340455059417581099288448038018449676449655928088558505389641937712976960609871669958457025347561796224277354567674792470746852914075271168000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (960376964585 : Int) * 337238837340455059417581099288448038018449676449655928088558505389641937712976960609871669958457025347561796224277354567674792470746852914075271168000000000000000000000 ≤ (294563879783903040316723120368293963700430875052675572669331209743453226822908219789792575988255419589957868047404244503529363763536864528668601986424005510518987817181 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12426795133238552729646540678429365439468864348477344014841942569111232777546993158997198348651471478259940709769574184372463338538841620717766912726185424594409619456 rfl
  have hInt114 : (294563879783903040316723120368293963700430875052675572669331209743453226822908219789792575988255419589957868047404244503529363763536864528668601986424005510518987817181 : Int) * 1099511627776 < ((960376964585 : Int)+1) * 337238837340455059417581099288448038018449676449655928088558505389641937712976960609871669958457025347561796224277354567674792470746852914075271168000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 324812042207216506687934558610018672578980812101178584073716562820530704935429967450874471609805553869301855514507780383302329132208011293357504255273814575405590380543 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS004G031082P03LogY * q11EdgeS004G031082P03LogH0)) - ((2 : Rat) * ((q11EdgeS004G031082P03LogY * q11EdgeS004G031082P03LogP6) / ((1 : Rat) - (q11EdgeS004G031082P03LogY ^ 2))))) + ((q11EdgeS004G031082P03LogK : Rat) * L2.lo))) = N3.frac (960376964585) 1099511627776 := root129_rdn_cert (960376964585 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (337238837340455059417581099288448038018449676449655928088558505389641937712976960609871669958457025347561796224277354567674792470746852914075271168000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((960376964586 : Int)-1) * 337238837340455059417581099288448038018449676449655928088558505389641937712976960609871669958457025347561796224277354567674792470746852914075271168000000000000000000000 < (294563879784193282659353836095034580909307585148742044283038615905981101356789333641008596396984730577213671289398464474967043351500273707820094493017485479582965432099 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 331551625728656319494145378945378679661168403032804967962638886290231986192053869769798761709201285385702781888620884886349466633736370045181340406710335888310690381823 rfl
  have hInt118 : (294563879784193282659353836095034580909307585148742044283038615905981101356789333641008596396984730577213671289398464474967043351500273707820094493017485479582965432099 : Int) * 1099511627776 ≤ (960376964586 : Int) * 337238837340455059417581099288448038018449676449655928088558505389641937712976960609871669958457025347561796224277354567674792470746852914075271168000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5687211611798739923435720343069358357281273416850960125919619099409951520923090840072908249255739961859014335656469681325325837010482868893930761289664111689309618176 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS004G031082P03LogY * q11EdgeS004G031082P03LogH0)) + ((2 : Rat) * ((q11EdgeS004G031082P03LogY * q11EdgeS004G031082P03LogP6) / ((1 : Rat) - (q11EdgeS004G031082P03LogY ^ 2))))) + ((q11EdgeS004G031082P03LogUp - q11EdgeS004G031082P03LogDown) / q11EdgeS004G031082P03LogDown)) + ((q11EdgeS004G031082P03LogK : Rat) * L2.hi))) = N3.frac (960376964586) 1099511627776 := root129_rup_cert (960376964586 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS004G031082P03LogPositive.lo = N3.frac (960376964585) (1099511627776) := rfl
  have hBridge121 : q11EdgeS004G031082P03LogPositive.hi = N3.frac (480188482293) (549755813888) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (960376964585 : Int) * 1099511627776 = (960376964585 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS004G031082P03LogY * q11EdgeS004G031082P03LogH0)) - ((2 : Rat) * ((q11EdgeS004G031082P03LogY * q11EdgeS004G031082P03LogP6) / ((1 : Rat) - (q11EdgeS004G031082P03LogY ^ 2))))) + ((q11EdgeS004G031082P03LogK : Rat) * L2.lo))) = q11EdgeS004G031082P03LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (960376964586 : Int) * 549755813888 = (480188482293 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS004G031082P03LogY * q11EdgeS004G031082P03LogH0)) + ((2 : Rat) * ((q11EdgeS004G031082P03LogY * q11EdgeS004G031082P03LogP6) / ((1 : Rat) - (q11EdgeS004G031082P03LogY ^ 2))))) + ((q11EdgeS004G031082P03LogUp - q11EdgeS004G031082P03LogDown) / q11EdgeS004G031082P03LogDown)) + ((q11EdgeS004G031082P03LogK : Rat) * L2.hi))) = q11EdgeS004G031082P03LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS004G031082P03LogValue : QI := ⟨((960376964585 : Rat) / 1099511627776), ((480188482293 : Rat) / 549755813888)⟩
theorem q11EdgeS004G031082P03LogValue_exact : logI q11EdgeS004G031082P03LogArgument = q11EdgeS004G031082P03LogValue := by
  refine q11LogI082_exact q11EdgeS004G031082P03LogArgument q11EdgeS004G031082P03LogK q11EdgeS004G031082P03LogPositive q11EdgeS004G031082P03LogValue q11EdgeS004G031082P03LogK_exact q11EdgeS004G031082P03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G031082P03LogArgument = N3.frac (6106370520820955284894950351511560784252561) (2549442767923656449735824360502527501562500) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (2549442767923656449735824360502527501562500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2549442767923656449735824360502527501562499 rfl
  have hInt7 : (0 : Int) * 2549442767923656449735824360502527501562500 < (6106370520820955284894950351511560784252561 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6106370520820955284894950351511560784252560 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G031082P03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G031082P03LogPositive.lo = N3.frac (960376964585) (1099511627776) := rfl
  have hBridge10 : q11EdgeS004G031082P03LogPositive.hi = N3.frac (480188482293) (549755813888) := rfl
  have hBridge11 : q11EdgeS004G031082P03LogValue.lo = N3.frac (960376964585) (1099511627776) := rfl
  have hBridge12 : q11EdgeS004G031082P03LogValue.hi = N3.frac (480188482293) (549755813888) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (960376964585 : Int) * 1099511627776 = (960376964585 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS004G031082P03LogPositive.lo = q11EdgeS004G031082P03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (480188482293 : Int) * 549755813888 = (480188482293 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS004G031082P03LogPositive.hi = q11EdgeS004G031082P03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G031082P03AtanMagnitude : Rat := ((1957990131641071016919 : Rat) / 1507529490662500000000)
def q11EdgeS004G031082P03AtanReduced : Rat := ((1507529490662500000000 : Rat) / 1957990131641071016919)
def q11EdgeS004G031082P03AtanRatio : Rat := ((156147567726786949243 : Rat) / 12354548998551784067676)
def q11EdgeS004G031082P03AtanDown : Rat := ((6948293555 : Rat) / 549755813888)
def q11EdgeS004G031082P03AtanUp : Rat := ((13896587111 : Rat) / 1099511627776)
def q11EdgeS004G031082P03AtanIndex : Nat := 3
theorem q11EdgeS004G031082P03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G031082P03AtanArgument = q11EdgeS004G031082P03AtanMagnitude := by
  have hBridge1 : q11EdgeS004G031082P03AtanArgument = N3.frac (1957990131641071016919) (1507529490662500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1507529490662500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1507529490662499999999 rfl
  have hInt5 : (0 : Int) * 1507529490662500000000 ≤ (1957990131641071016919 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1957990131641071016919 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G031082P03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G031082P03AtanMagnitude = N3.frac (1957990131641071016919) (1507529490662500000000) := rfl
  have hInt8 : (1507529490662500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1507529490662500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1957990131641071016919 : Int) * 1507529490662500000000 = (1957990131641071016919 : Int) * 1507529490662500000000 := rfl
  have hBridge11 : q11EdgeS004G031082P03AtanArgument = q11EdgeS004G031082P03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G031082P03AtanReduced_exact : q11AtanPArg082 q11EdgeS004G031082P03AtanMagnitude = q11EdgeS004G031082P03AtanReduced := by
  have hBridge1 : q11EdgeS004G031082P03AtanMagnitude = N3.frac (1957990131641071016919) (1507529490662500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1507529490662500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1507529490662499999999 rfl
  have hInt5 : (1 : Int) * 1507529490662500000000 < (1957990131641071016919 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 450460640978571016918 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G031082P03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1507529490662500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1957990131641071016919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1957990131641071016919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 1507529490662500000000 * (1957990131641071016919 : Int) = (1507529490662500000000 : Int) * 1 * (1957990131641071016919 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G031082P03AtanMagnitude) = N3.frac (1507529490662500000000) (1957990131641071016919) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G031082P03AtanReduced = N3.frac (1507529490662500000000) (1957990131641071016919) := rfl
  have hInt14 : (1957990131641071016919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1957990131641071016919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1507529490662500000000 : Int) * 1957990131641071016919 = (1507529490662500000000 : Int) * 1957990131641071016919 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G031082P03AtanMagnitude) = q11EdgeS004G031082P03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G031082P03AtanIndex_exact : atIdx q11EdgeS004G031082P03AtanReduced = q11EdgeS004G031082P03AtanIndex := by
  have hBridge1 : q11EdgeS004G031082P03AtanReduced = N3.frac (1507529490662500000000) (1957990131641071016919) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (1957990131641071016919 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1957990131641071016918 rfl
  have hInt12 : (1 : Int) * 1957990131641071016919 ≤ (1507529490662500000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10102245793658928983081 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G031082P03AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (1957990131641071016919 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1957990131641071016918 rfl
  have hInt24 : (3 : Int) * 1957990131641071016919 ≤ (1507529490662500000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6186265530376786949243 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS004G031082P03AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt35 : 0 < (1957990131641071016919 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1957990131641071016918 rfl
  have hInt36 : (5 : Int) * 1957990131641071016919 ≤ (1507529490662500000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2270285267094644915405 rfl
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS004G031082P03AtanReduced := by simpa only [hBridge33, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_neg (not_lt_of_ge hBridge37), q11EdgeS004G031082P03AtanIndex]
theorem q11EdgeS004G031082P03AtanRatio_exact : (q11EdgeS004G031082P03AtanReduced - (q11EdgeS004G031082P03AtanIndex : Rat) / 4) / (1 + q11EdgeS004G031082P03AtanReduced * ((q11EdgeS004G031082P03AtanIndex : Rat) / 4)) = q11EdgeS004G031082P03AtanRatio := by
  have hBridge1 : q11EdgeS004G031082P03AtanReduced = N3.frac (1507529490662500000000) (1957990131641071016919) := rfl
  have hBridge2 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge3 : (q11EdgeS004G031082P03AtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS004G031082P03AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS004G031082P03AtanIndex : Rat) = N3.frac (3) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G031082P03AtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (1957990131641071016919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7831960526564284067676 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1507529490662500000000 : Int) * 4 - (3 : Int) * 1957990131641071016919) * (7831960526564284067676 : Int) = (156147567726786949243 : Int) * 1957990131641071016919 * 4 := rfl
  have hBridge16 : (q11EdgeS004G031082P03AtanReduced - ((q11EdgeS004G031082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (156147567726786949243) (7831960526564284067676) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (1957990131641071016919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (652663377213690338973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1507529490662500000000 : Int) * (3 : Int) * (652663377213690338973 : Int) = (376882372665625000000 : Int) * 1957990131641071016919 * 4 := rfl
  have hBridge22 : (q11EdgeS004G031082P03AtanReduced * ((q11EdgeS004G031082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (376882372665625000000) (652663377213690338973) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (652663377213690338973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (652663377213690338973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 652663377213690338973 + (376882372665625000000 : Int) * 1) * (652663377213690338973 : Int) = (1029545749879315338973 : Int) * 1 * 652663377213690338973 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G031082P03AtanReduced * ((q11EdgeS004G031082P03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1029545749879315338973) (652663377213690338973) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (7831960526564284067676 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (652663377213690338973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (12354548998551784067676 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1029545749879315338973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (156147567726786949243 : Int) * 652663377213690338973 * (12354548998551784067676 : Int) = (156147567726786949243 : Int) * 7831960526564284067676 * (1029545749879315338973 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G031082P03AtanReduced - ((q11EdgeS004G031082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G031082P03AtanReduced * ((q11EdgeS004G031082P03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (156147567726786949243) (12354548998551784067676) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G031082P03AtanRatio = N3.frac (156147567726786949243) (12354548998551784067676) := rfl
  have hInt35 : (12354548998551784067676 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (12354548998551784067676 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (156147567726786949243 : Int) * 12354548998551784067676 = (156147567726786949243 : Int) * 12354548998551784067676 := rfl
  have hBridge38 : ((q11EdgeS004G031082P03AtanReduced - ((q11EdgeS004G031082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G031082P03AtanReduced * ((q11EdgeS004G031082P03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G031082P03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G031082P03AtanDown_exact : rdn q11EdgeS004G031082P03AtanRatio = q11EdgeS004G031082P03AtanDown := by
  have hBridge1 : q11EdgeS004G031082P03AtanRatio = N3.frac (156147567726786949243) (12354548998551784067676) := rfl
  have hInt2 : 0 < (12354548998551784067676 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (13896587110 : Int) * 12354548998551784067676 ≤ (156147567726786949243 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1404591458154351717208 rfl
  have hInt4 : (156147567726786949243 : Int) * 1099511627776 < ((13896587110 : Int)+1) * 12354548998551784067676 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10949957540397432350467 rfl
  have hBridge5 : (rdn q11EdgeS004G031082P03AtanRatio) = N3.frac (13896587110) 1099511627776 := root129_rdn_cert (13896587110 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G031082P03AtanDown = N3.frac (6948293555) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (13896587110 : Int) * 549755813888 = (6948293555 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G031082P03AtanRatio) = q11EdgeS004G031082P03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G031082P03AtanUp_exact : rup q11EdgeS004G031082P03AtanRatio = q11EdgeS004G031082P03AtanUp := by
  have hBridge1 : q11EdgeS004G031082P03AtanRatio = N3.frac (156147567726786949243) (12354548998551784067676) := rfl
  have hInt2 : 0 < (12354548998551784067676 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((13896587111 : Int)-1) * 12354548998551784067676 < (156147567726786949243 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1404591458154351717207 rfl
  have hInt4 : (156147567726786949243 : Int) * 1099511627776 ≤ (13896587111 : Int) * 12354548998551784067676 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10949957540397432350468 rfl
  have hBridge5 : (rup q11EdgeS004G031082P03AtanRatio) = N3.frac (13896587111) 1099511627776 := root129_rup_cert (13896587111 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G031082P03AtanUp = N3.frac (13896587111) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (13896587111 : Int) * 1099511627776 = (13896587111 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G031082P03AtanRatio) = q11EdgeS004G031082P03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G031082P03AtanH0 : Rat := ((249637819353724975512505318789694172052632314619824516729190798146358558991852409094224212016178310817587820506897514351 : Rat) / (99 * 2 ^ 390))
def q11EdgeS004G031082P03AtanH1 : Rat := ((275315691792950114740433104047096311081449873493641136957150572785809615266435454041411966307113 : Rat) / (99 * 2 ^ 312))
def q11EdgeS004G031082P03AtanH2 : Rat := ((2732779744186478200752065325141527790610066420985853719610026655424644091 : Rat) / (495 * 2 ^ 234))
def q11EdgeS004G031082P03AtanH3 : Rat := ((9041917992574658309247343487851275808191858257839 : Rat) / (693 * 2 ^ 156))
def q11EdgeS004G031082P03AtanH4 : Rat := ((3324111494890292139599759 : Rat) / (99 * 2 ^ 78))
def q11EdgeS004G031082P03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G031082P03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G031082P03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G031082P03AtanP1 : Rat := ((48278783326454538025 : Rat) / (1 * 2 ^ 78))
def q11EdgeS004G031082P03AtanP2 : Rat := ((2330840919482744707921012547116170900625 : Rat) / (1 * 2 ^ 156))
def q11EdgeS004G031082P03AtanP3 : Rat := ((112530163720141499577622591485866599961227056745482558765625 : Rat) / (1 * 2 ^ 234))
def q11EdgeS004G031082P03AtanP4 : Rat := ((5432819391935166798539041382487316877797768693463700406907325961902023625390625 : Rat) / (1 * 2 ^ 312))
def q11EdgeS004G031082P03AtanP5 : Rat := ((262289910274998412702927383901506171241690349399183468522590644668869681751921147548907144541015625 : Rat) / (1 * 2 ^ 390))
def q11EdgeS004G031082P03AtanP6 : Rat := ((12663037746881850179672382158680960491226428166229922687200759860557924402142841970876860797751670923743531523681640625 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS004G031082P03AtanH6_exact : hsum (-q11EdgeS004G031082P03AtanDown ^ 2) 6 0 = q11EdgeS004G031082P03AtanH6 := by
  have hBridge1 : q11EdgeS004G031082P03AtanDown = N3.frac (6948293555) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6948293555 : Int) * (6948293555 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (48278783326454538025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G031082P03AtanDown * q11EdgeS004G031082P03AtanDown) = N3.frac (48278783326454538025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G031082P03AtanDown ^ 2) = (q11EdgeS004G031082P03AtanDown * q11EdgeS004G031082P03AtanDown) := pow_two q11EdgeS004G031082P03AtanDown
  have hBridge8 : (q11EdgeS004G031082P03AtanDown ^ 2) = N3.frac (48278783326454538025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G031082P03AtanDown ^ 2)) = N3.frac (-48278783326454538025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (48278783326454538025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G031082P03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G031082P03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G031082P03AtanH5_exact : hsum (-q11EdgeS004G031082P03AtanDown ^ 2) 5 1 = q11EdgeS004G031082P03AtanH5 := by
  have hBridge1 : q11EdgeS004G031082P03AtanDown = N3.frac (6948293555) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6948293555 : Int) * (6948293555 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (48278783326454538025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G031082P03AtanDown * q11EdgeS004G031082P03AtanDown) = N3.frac (48278783326454538025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G031082P03AtanDown ^ 2) = (q11EdgeS004G031082P03AtanDown * q11EdgeS004G031082P03AtanDown) := pow_two q11EdgeS004G031082P03AtanDown
  have hBridge8 : (q11EdgeS004G031082P03AtanDown ^ 2) = N3.frac (48278783326454538025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G031082P03AtanDown ^ 2)) = N3.frac (-48278783326454538025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (48278783326454538025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G031082P03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G031082P03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-48278783326454538025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G031082P03AtanDown ^ 2)) * q11EdgeS004G031082P03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G031082P03AtanDown ^ 2)) * q11EdgeS004G031082P03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G031082P03AtanDown ^ 2)) * q11EdgeS004G031082P03AtanH6)) = q11EdgeS004G031082P03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G031082P03AtanDown ^ 2) 5 0 q11EdgeS004G031082P03AtanH6 q11EdgeS004G031082P03AtanH5 q11EdgeS004G031082P03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_b368729155c76692 : q11EdgeS004G031082P03AtanH4 = N3.frac (3324111494890292139599759) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS004G031082P03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G031082P03AtanH4_exact : hsum (-q11EdgeS004G031082P03AtanDown ^ 2) 4 2 = q11EdgeS004G031082P03AtanH4 := by
  have hBridge1 : q11EdgeS004G031082P03AtanDown = N3.frac (6948293555) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6948293555 : Int) * (6948293555 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (48278783326454538025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G031082P03AtanDown * q11EdgeS004G031082P03AtanDown) = N3.frac (48278783326454538025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G031082P03AtanDown ^ 2) = (q11EdgeS004G031082P03AtanDown * q11EdgeS004G031082P03AtanDown) := pow_two q11EdgeS004G031082P03AtanDown
  have hBridge8 : (q11EdgeS004G031082P03AtanDown ^ 2) = N3.frac (48278783326454538025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G031082P03AtanDown ^ 2)) = N3.frac (-48278783326454538025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (48278783326454538025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G031082P03AtanH4 = N3.frac (3324111494890292139599759) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_b368729155c76692
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G031082P03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-48278783326454538025 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-48278783326454538025 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G031082P03AtanDown ^ 2)) * q11EdgeS004G031082P03AtanH5) = N3.frac (-48278783326454538025) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-48278783326454538025 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3324111494890292139599759 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G031082P03AtanDown ^ 2)) * q11EdgeS004G031082P03AtanH5)) = N3.frac (3324111494890292139599759) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3324111494890292139599759 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3324111494890292139599759 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G031082P03AtanDown ^ 2)) * q11EdgeS004G031082P03AtanH5)) = q11EdgeS004G031082P03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G031082P03AtanDown ^ 2) 4 1 q11EdgeS004G031082P03AtanH5 q11EdgeS004G031082P03AtanH4 q11EdgeS004G031082P03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_dce63ddd88df5f55 : q11EdgeS004G031082P03AtanH3 = N3.frac (9041917992574658309247343487851275808191858257839) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS004G031082P03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G031082P03AtanH3_exact : hsum (-q11EdgeS004G031082P03AtanDown ^ 2) 3 3 = q11EdgeS004G031082P03AtanH3 := by
  have hBridge1 : q11EdgeS004G031082P03AtanDown = N3.frac (6948293555) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6948293555 : Int) * (6948293555 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (48278783326454538025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G031082P03AtanDown * q11EdgeS004G031082P03AtanDown) = N3.frac (48278783326454538025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G031082P03AtanDown ^ 2) = (q11EdgeS004G031082P03AtanDown * q11EdgeS004G031082P03AtanDown) := pow_two q11EdgeS004G031082P03AtanDown
  have hBridge8 : (q11EdgeS004G031082P03AtanDown ^ 2) = N3.frac (48278783326454538025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G031082P03AtanDown ^ 2)) = N3.frac (-48278783326454538025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (48278783326454538025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G031082P03AtanH3 = N3.frac (9041917992574658309247343487851275808191858257839) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_dce63ddd88df5f55
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G031082P03AtanH4 = N3.frac (3324111494890292139599759) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_b368729155c76692
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-48278783326454538025 : Int) * (3324111494890292139599759 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-160484058614785305422344940103625132746335975 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G031082P03AtanDown ^ 2)) * q11EdgeS004G031082P03AtanH4) = N3.frac (-160484058614785305422344940103625132746335975) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-160484058614785305422344940103625132746335975 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9041917992574658309247343487851275808191858257839 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G031082P03AtanDown ^ 2)) * q11EdgeS004G031082P03AtanH4)) = N3.frac (9041917992574658309247343487851275808191858257839) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9041917992574658309247343487851275808191858257839 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9041917992574658309247343487851275808191858257839 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G031082P03AtanDown ^ 2)) * q11EdgeS004G031082P03AtanH4)) = q11EdgeS004G031082P03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G031082P03AtanDown ^ 2) 3 2 q11EdgeS004G031082P03AtanH4 q11EdgeS004G031082P03AtanH3 q11EdgeS004G031082P03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_68c42cd6b8e366cf : q11EdgeS004G031082P03AtanH2 = N3.frac (2732779744186478200752065325141527790610066420985853719610026655424644091) (((495 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS004G031082P03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G031082P03AtanH2_exact : hsum (-q11EdgeS004G031082P03AtanDown ^ 2) 2 4 = q11EdgeS004G031082P03AtanH2 := by
  have hBridge1 : q11EdgeS004G031082P03AtanDown = N3.frac (6948293555) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6948293555 : Int) * (6948293555 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (48278783326454538025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G031082P03AtanDown * q11EdgeS004G031082P03AtanDown) = N3.frac (48278783326454538025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G031082P03AtanDown ^ 2) = (q11EdgeS004G031082P03AtanDown * q11EdgeS004G031082P03AtanDown) := pow_two q11EdgeS004G031082P03AtanDown
  have hBridge8 : (q11EdgeS004G031082P03AtanDown ^ 2) = N3.frac (48278783326454538025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G031082P03AtanDown ^ 2)) = N3.frac (-48278783326454538025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (48278783326454538025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G031082P03AtanH2 = N3.frac (2732779744186478200752065325141527790610066420985853719610026655424644091) (((495 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_68c42cd6b8e366cf
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G031082P03AtanH3 = N3.frac (9041917992574658309247343487851275808191858257839) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_dce63ddd88df5f55
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((99 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-48278783326454538025 : Int) * (9041917992574658309247343487851275808191858257839 : Int) * (((99 * 2 ^ 234 : Nat) : Int) : Int) = (-62361828517011814419599264034857712114546398723871246866587439975425 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G031082P03AtanDown ^ 2)) * q11EdgeS004G031082P03AtanH3) = N3.frac (-62361828517011814419599264034857712114546398723871246866587439975425) (((99 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((495 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 234 : Nat) : Int) + (-62361828517011814419599264034857712114546398723871246866587439975425 : Int) * 5) * (((495 * 2 ^ 234 : Nat) : Int) : Int) = (2732779744186478200752065325141527790610066420985853719610026655424644091 : Int) * 5 * ((99 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G031082P03AtanDown ^ 2)) * q11EdgeS004G031082P03AtanH3)) = N3.frac (2732779744186478200752065325141527790610066420985853719610026655424644091) (((495 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (2732779744186478200752065325141527790610066420985853719610026655424644091 : Int) * ((495 * 2 ^ 234 : Nat) : Int) = (2732779744186478200752065325141527790610066420985853719610026655424644091 : Int) * ((495 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G031082P03AtanDown ^ 2)) * q11EdgeS004G031082P03AtanH3)) = q11EdgeS004G031082P03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G031082P03AtanDown ^ 2) 2 3 q11EdgeS004G031082P03AtanH3 q11EdgeS004G031082P03AtanH2 q11EdgeS004G031082P03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_1b2464b2b0d71372 : q11EdgeS004G031082P03AtanH1 = N3.frac (275315691792950114740433104047096311081449873493641136957150572785809615266435454041411966307113) (((99 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS004G031082P03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G031082P03AtanH1_exact : hsum (-q11EdgeS004G031082P03AtanDown ^ 2) 1 5 = q11EdgeS004G031082P03AtanH1 := by
  have hBridge1 : q11EdgeS004G031082P03AtanDown = N3.frac (6948293555) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6948293555 : Int) * (6948293555 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (48278783326454538025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G031082P03AtanDown * q11EdgeS004G031082P03AtanDown) = N3.frac (48278783326454538025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G031082P03AtanDown ^ 2) = (q11EdgeS004G031082P03AtanDown * q11EdgeS004G031082P03AtanDown) := pow_two q11EdgeS004G031082P03AtanDown
  have hBridge8 : (q11EdgeS004G031082P03AtanDown ^ 2) = N3.frac (48278783326454538025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G031082P03AtanDown ^ 2)) = N3.frac (-48278783326454538025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (48278783326454538025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G031082P03AtanH1 = N3.frac (275315691792950114740433104047096311081449873493641136957150572785809615266435454041411966307113) (((99 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_1b2464b2b0d71372
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G031082P03AtanH2 = N3.frac (2732779744186478200752065325141527790610066420985853719610026655424644091) (((495 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_68c42cd6b8e366cf
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((99 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-48278783326454538025 : Int) * (2732779744186478200752065325141527790610066420985853719610026655424644091 : Int) * (((99 * 2 ^ 312 : Nat) : Int) : Int) = (-26387056229700568300162763822516191555006341396134168835259472523396259975241859985490212055 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((495 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G031082P03AtanDown ^ 2)) * q11EdgeS004G031082P03AtanH2) = N3.frac (-26387056229700568300162763822516191555006341396134168835259472523396259975241859985490212055) (((99 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((99 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 312 : Nat) : Int) + (-26387056229700568300162763822516191555006341396134168835259472523396259975241859985490212055 : Int) * 3) * (((99 * 2 ^ 312 : Nat) : Int) : Int) = (275315691792950114740433104047096311081449873493641136957150572785809615266435454041411966307113 : Int) * 3 * ((99 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G031082P03AtanDown ^ 2)) * q11EdgeS004G031082P03AtanH2)) = N3.frac (275315691792950114740433104047096311081449873493641136957150572785809615266435454041411966307113) (((99 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (275315691792950114740433104047096311081449873493641136957150572785809615266435454041411966307113 : Int) * ((99 * 2 ^ 312 : Nat) : Int) = (275315691792950114740433104047096311081449873493641136957150572785809615266435454041411966307113 : Int) * ((99 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G031082P03AtanDown ^ 2)) * q11EdgeS004G031082P03AtanH2)) = q11EdgeS004G031082P03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G031082P03AtanDown ^ 2) 1 4 q11EdgeS004G031082P03AtanH2 q11EdgeS004G031082P03AtanH1 q11EdgeS004G031082P03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_4481cf8a924443fa : q11EdgeS004G031082P03AtanH0 = N3.frac (249637819353724975512505318789694172052632314619824516729190798146358558991852409094224212016178310817587820506897514351) (((99 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS004G031082P03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G031082P03AtanH0_exact : hsum (-q11EdgeS004G031082P03AtanDown ^ 2) 0 6 = q11EdgeS004G031082P03AtanH0 := by
  have hBridge1 : q11EdgeS004G031082P03AtanDown = N3.frac (6948293555) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6948293555 : Int) * (6948293555 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (48278783326454538025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G031082P03AtanDown * q11EdgeS004G031082P03AtanDown) = N3.frac (48278783326454538025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G031082P03AtanDown ^ 2) = (q11EdgeS004G031082P03AtanDown * q11EdgeS004G031082P03AtanDown) := pow_two q11EdgeS004G031082P03AtanDown
  have hBridge8 : (q11EdgeS004G031082P03AtanDown ^ 2) = N3.frac (48278783326454538025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G031082P03AtanDown ^ 2)) = N3.frac (-48278783326454538025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (48278783326454538025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G031082P03AtanH0 = N3.frac (249637819353724975512505318789694172052632314619824516729190798146358558991852409094224212016178310817587820506897514351) (((99 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_4481cf8a924443fa
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G031082P03AtanH1 = N3.frac (275315691792950114740433104047096311081449873493641136957150572785809615266435454041411966307113) (((99 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_1b2464b2b0d71372
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-48278783326454538025 : Int) * (275315691792950114740433104047096311081449873493641136957150572785809615266435454041411966307113 : Int) * (((99 * 2 ^ 390 : Nat) : Int) : Int) = (-13291906630444776494679284815765016352913397844553358929588862942334152353917339696578974772514682562974439686471825 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G031082P03AtanDown ^ 2)) * q11EdgeS004G031082P03AtanH1) = N3.frac (-13291906630444776494679284815765016352913397844553358929588862942334152353917339696578974772514682562974439686471825) (((99 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((99 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 390 : Nat) : Int) + (-13291906630444776494679284815765016352913397844553358929588862942334152353917339696578974772514682562974439686471825 : Int) * 1) * (((99 * 2 ^ 390 : Nat) : Int) : Int) = (249637819353724975512505318789694172052632314619824516729190798146358558991852409094224212016178310817587820506897514351 : Int) * 1 * ((99 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G031082P03AtanDown ^ 2)) * q11EdgeS004G031082P03AtanH1)) = N3.frac (249637819353724975512505318789694172052632314619824516729190798146358558991852409094224212016178310817587820506897514351) (((99 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (249637819353724975512505318789694172052632314619824516729190798146358558991852409094224212016178310817587820506897514351 : Int) * ((99 * 2 ^ 390 : Nat) : Int) = (249637819353724975512505318789694172052632314619824516729190798146358558991852409094224212016178310817587820506897514351 : Int) * ((99 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G031082P03AtanDown ^ 2)) * q11EdgeS004G031082P03AtanH1)) = q11EdgeS004G031082P03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G031082P03AtanDown ^ 2) 0 5 q11EdgeS004G031082P03AtanH1 q11EdgeS004G031082P03AtanH0 q11EdgeS004G031082P03AtanH1_exact hBridge33
theorem q11EdgeS004G031082P03AtanP0_exact : (q11EdgeS004G031082P03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G031082P03AtanP0 := by
  have hBridge1 : q11EdgeS004G031082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G031082P03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_cf2e573dbeed5f95 : q11EdgeS004G031082P03AtanP1 = N3.frac (48278783326454538025) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS004G031082P03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G031082P03AtanP1_exact : (q11EdgeS004G031082P03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G031082P03AtanP1 := by
  have hBridge1 : q11EdgeS004G031082P03AtanP1 = N3.frac (48278783326454538025) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_cf2e573dbeed5f95
  have hBridge2 : q11EdgeS004G031082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G031082P03AtanDown = N3.frac (6948293555) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6948293555 : Int) * (6948293555 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (48278783326454538025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G031082P03AtanDown * q11EdgeS004G031082P03AtanDown) = N3.frac (48278783326454538025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G031082P03AtanDown ^ 2) = (q11EdgeS004G031082P03AtanDown * q11EdgeS004G031082P03AtanDown) := pow_two q11EdgeS004G031082P03AtanDown
  have hBridge10 : (q11EdgeS004G031082P03AtanDown ^ 2) = N3.frac (48278783326454538025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (48278783326454538025 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (48278783326454538025 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G031082P03AtanP0 * (q11EdgeS004G031082P03AtanDown ^ 2)) = N3.frac (48278783326454538025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (48278783326454538025 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (48278783326454538025 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G031082P03AtanP0 * (q11EdgeS004G031082P03AtanDown ^ 2)) = q11EdgeS004G031082P03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G031082P03AtanDown ^ 2) 0 q11EdgeS004G031082P03AtanP0 q11EdgeS004G031082P03AtanP1 q11EdgeS004G031082P03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_f82ffff6bfb71711 : q11EdgeS004G031082P03AtanP2 = N3.frac (2330840919482744707921012547116170900625) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS004G031082P03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G031082P03AtanP2_exact : (q11EdgeS004G031082P03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G031082P03AtanP2 := by
  have hBridge1 : q11EdgeS004G031082P03AtanP2 = N3.frac (2330840919482744707921012547116170900625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_f82ffff6bfb71711
  have hBridge2 : q11EdgeS004G031082P03AtanP1 = N3.frac (48278783326454538025) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_cf2e573dbeed5f95
  have hBridge3 : q11EdgeS004G031082P03AtanDown = N3.frac (6948293555) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6948293555 : Int) * (6948293555 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (48278783326454538025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G031082P03AtanDown * q11EdgeS004G031082P03AtanDown) = N3.frac (48278783326454538025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G031082P03AtanDown ^ 2) = (q11EdgeS004G031082P03AtanDown * q11EdgeS004G031082P03AtanDown) := pow_two q11EdgeS004G031082P03AtanDown
  have hBridge10 : (q11EdgeS004G031082P03AtanDown ^ 2) = N3.frac (48278783326454538025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (48278783326454538025 : Int) * (48278783326454538025 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (2330840919482744707921012547116170900625 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G031082P03AtanP1 * (q11EdgeS004G031082P03AtanDown ^ 2)) = N3.frac (2330840919482744707921012547116170900625) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2330840919482744707921012547116170900625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (2330840919482744707921012547116170900625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G031082P03AtanP1 * (q11EdgeS004G031082P03AtanDown ^ 2)) = q11EdgeS004G031082P03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G031082P03AtanDown ^ 2) 1 q11EdgeS004G031082P03AtanP1 q11EdgeS004G031082P03AtanP2 q11EdgeS004G031082P03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_94a38370b19e940f : q11EdgeS004G031082P03AtanP3 = N3.frac (112530163720141499577622591485866599961227056745482558765625) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS004G031082P03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G031082P03AtanP3_exact : (q11EdgeS004G031082P03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G031082P03AtanP3 := by
  have hBridge1 : q11EdgeS004G031082P03AtanP3 = N3.frac (112530163720141499577622591485866599961227056745482558765625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_94a38370b19e940f
  have hBridge2 : q11EdgeS004G031082P03AtanP2 = N3.frac (2330840919482744707921012547116170900625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_f82ffff6bfb71711
  have hBridge3 : q11EdgeS004G031082P03AtanDown = N3.frac (6948293555) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6948293555 : Int) * (6948293555 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (48278783326454538025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G031082P03AtanDown * q11EdgeS004G031082P03AtanDown) = N3.frac (48278783326454538025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G031082P03AtanDown ^ 2) = (q11EdgeS004G031082P03AtanDown * q11EdgeS004G031082P03AtanDown) := pow_two q11EdgeS004G031082P03AtanDown
  have hBridge10 : (q11EdgeS004G031082P03AtanDown ^ 2) = N3.frac (48278783326454538025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2330840919482744707921012547116170900625 : Int) * (48278783326454538025 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (112530163720141499577622591485866599961227056745482558765625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G031082P03AtanP2 * (q11EdgeS004G031082P03AtanDown ^ 2)) = N3.frac (112530163720141499577622591485866599961227056745482558765625) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (112530163720141499577622591485866599961227056745482558765625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (112530163720141499577622591485866599961227056745482558765625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G031082P03AtanP2 * (q11EdgeS004G031082P03AtanDown ^ 2)) = q11EdgeS004G031082P03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G031082P03AtanDown ^ 2) 2 q11EdgeS004G031082P03AtanP2 q11EdgeS004G031082P03AtanP3 q11EdgeS004G031082P03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_e993a872c882b38d : q11EdgeS004G031082P03AtanP4 = N3.frac (5432819391935166798539041382487316877797768693463700406907325961902023625390625) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS004G031082P03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G031082P03AtanP4_exact : (q11EdgeS004G031082P03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G031082P03AtanP4 := by
  have hBridge1 : q11EdgeS004G031082P03AtanP4 = N3.frac (5432819391935166798539041382487316877797768693463700406907325961902023625390625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_e993a872c882b38d
  have hBridge2 : q11EdgeS004G031082P03AtanP3 = N3.frac (112530163720141499577622591485866599961227056745482558765625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_94a38370b19e940f
  have hBridge3 : q11EdgeS004G031082P03AtanDown = N3.frac (6948293555) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6948293555 : Int) * (6948293555 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (48278783326454538025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G031082P03AtanDown * q11EdgeS004G031082P03AtanDown) = N3.frac (48278783326454538025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G031082P03AtanDown ^ 2) = (q11EdgeS004G031082P03AtanDown * q11EdgeS004G031082P03AtanDown) := pow_two q11EdgeS004G031082P03AtanDown
  have hBridge10 : (q11EdgeS004G031082P03AtanDown ^ 2) = N3.frac (48278783326454538025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (112530163720141499577622591485866599961227056745482558765625 : Int) * (48278783326454538025 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (5432819391935166798539041382487316877797768693463700406907325961902023625390625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G031082P03AtanP3 * (q11EdgeS004G031082P03AtanDown ^ 2)) = N3.frac (5432819391935166798539041382487316877797768693463700406907325961902023625390625) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5432819391935166798539041382487316877797768693463700406907325961902023625390625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (5432819391935166798539041382487316877797768693463700406907325961902023625390625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G031082P03AtanP3 * (q11EdgeS004G031082P03AtanDown ^ 2)) = q11EdgeS004G031082P03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G031082P03AtanDown ^ 2) 3 q11EdgeS004G031082P03AtanP3 q11EdgeS004G031082P03AtanP4 q11EdgeS004G031082P03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_fef26649bb9db603 : q11EdgeS004G031082P03AtanP5 = N3.frac (262289910274998412702927383901506171241690349399183468522590644668869681751921147548907144541015625) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS004G031082P03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G031082P03AtanP5_exact : (q11EdgeS004G031082P03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G031082P03AtanP5 := by
  have hBridge1 : q11EdgeS004G031082P03AtanP5 = N3.frac (262289910274998412702927383901506171241690349399183468522590644668869681751921147548907144541015625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_fef26649bb9db603
  have hBridge2 : q11EdgeS004G031082P03AtanP4 = N3.frac (5432819391935166798539041382487316877797768693463700406907325961902023625390625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_e993a872c882b38d
  have hBridge3 : q11EdgeS004G031082P03AtanDown = N3.frac (6948293555) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6948293555 : Int) * (6948293555 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (48278783326454538025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G031082P03AtanDown * q11EdgeS004G031082P03AtanDown) = N3.frac (48278783326454538025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G031082P03AtanDown ^ 2) = (q11EdgeS004G031082P03AtanDown * q11EdgeS004G031082P03AtanDown) := pow_two q11EdgeS004G031082P03AtanDown
  have hBridge10 : (q11EdgeS004G031082P03AtanDown ^ 2) = N3.frac (48278783326454538025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5432819391935166798539041382487316877797768693463700406907325961902023625390625 : Int) * (48278783326454538025 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (262289910274998412702927383901506171241690349399183468522590644668869681751921147548907144541015625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G031082P03AtanP4 * (q11EdgeS004G031082P03AtanDown ^ 2)) = N3.frac (262289910274998412702927383901506171241690349399183468522590644668869681751921147548907144541015625) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (262289910274998412702927383901506171241690349399183468522590644668869681751921147548907144541015625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (262289910274998412702927383901506171241690349399183468522590644668869681751921147548907144541015625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G031082P03AtanP4 * (q11EdgeS004G031082P03AtanDown ^ 2)) = q11EdgeS004G031082P03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G031082P03AtanDown ^ 2) 4 q11EdgeS004G031082P03AtanP4 q11EdgeS004G031082P03AtanP5 q11EdgeS004G031082P03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_35bb4495063e55c6 : q11EdgeS004G031082P03AtanP6 = N3.frac (12663037746881850179672382158680960491226428166229922687200759860557924402142841970876860797751670923743531523681640625) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS004G031082P03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G031082P03AtanP6_exact : (q11EdgeS004G031082P03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G031082P03AtanP6 := by
  have hBridge1 : q11EdgeS004G031082P03AtanP6 = N3.frac (12663037746881850179672382158680960491226428166229922687200759860557924402142841970876860797751670923743531523681640625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_35bb4495063e55c6
  have hBridge2 : q11EdgeS004G031082P03AtanP5 = N3.frac (262289910274998412702927383901506171241690349399183468522590644668869681751921147548907144541015625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_fef26649bb9db603
  have hBridge3 : q11EdgeS004G031082P03AtanDown = N3.frac (6948293555) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6948293555 : Int) * (6948293555 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (48278783326454538025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G031082P03AtanDown * q11EdgeS004G031082P03AtanDown) = N3.frac (48278783326454538025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G031082P03AtanDown ^ 2) = (q11EdgeS004G031082P03AtanDown * q11EdgeS004G031082P03AtanDown) := pow_two q11EdgeS004G031082P03AtanDown
  have hBridge10 : (q11EdgeS004G031082P03AtanDown ^ 2) = N3.frac (48278783326454538025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (262289910274998412702927383901506171241690349399183468522590644668869681751921147548907144541015625 : Int) * (48278783326454538025 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (12663037746881850179672382158680960491226428166229922687200759860557924402142841970876860797751670923743531523681640625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G031082P03AtanP5 * (q11EdgeS004G031082P03AtanDown ^ 2)) = N3.frac (12663037746881850179672382158680960491226428166229922687200759860557924402142841970876860797751670923743531523681640625) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (12663037746881850179672382158680960491226428166229922687200759860557924402142841970876860797751670923743531523681640625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (12663037746881850179672382158680960491226428166229922687200759860557924402142841970876860797751670923743531523681640625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G031082P03AtanP5 * (q11EdgeS004G031082P03AtanDown ^ 2)) = q11EdgeS004G031082P03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G031082P03AtanDown ^ 2) 5 q11EdgeS004G031082P03AtanP5 q11EdgeS004G031082P03AtanP6 q11EdgeS004G031082P03AtanP5_exact hBridge19
def q11EdgeS004G031082P03AtanSeries : QI := ⟨((6815089330158559022946125017475713704525760618499473372305724526491940821988400161937185164613156639592279331297217424528302681835798267394614712814621335 : Rat) / (1287 * 2 ^ 507)), ((6815089330648999743680600690974820088259500835476425248210316811940531001461110843018882905980244224665863289680302200661044654995645601940772598946114921 : Rat) / (1287 * 2 ^ 507))⟩
def q11EdgeS004G031082P03AtanShifted : QI := ⟨((168714533720759913347003848569140600281416875839137359786084764807536098145828325636538840533896038401454334241551397539516128893033986301565184721157142224366204064967811 : Rat) / (613689422607421875 * 2 ^ 507)), ((168714533720993773706803100577903668104270075337730472373939223153686277293850514856917898627182365788571164275956383407667388526077411418296796116089811178314240796840829 : Rat) / (613689422607421875 * 2 ^ 507))⟩
def q11EdgeS004G031082P03AtanPositive : QI := ⟨((235187757337538887599924170415842817263500446668615903147262338067585645735319087064967668262115334955825404257767338244296709120751064017792485621818513042937937630407811 : Rat) / (613689422607421875 * 2 ^ 507)), ((235187757337772747961009083347568023326925843170327033346476299072810966602111111487598839452317194615932581157657992645850431877107529238097358311054940084306516908364669 : Rat) / (613689422607421875 * 2 ^ 507))⟩
def q11EdgeS004G031082P03AtanValue : QI := ⟨((1005676027343 : Rat) / 1099511627776), ((1005676027345 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_007707287f95799b : q11EdgeS004G031082P03AtanSeries.lo = N3.frac (6815089330158559022946125017475713704525760618499473372305724526491940821988400161937185164613156639592279331297217424528302681835798267394614712814621335) (((1287 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G031082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_264310ac6f249d92 : q11EdgeS004G031082P03AtanSeries.hi = N3.frac (6815089330648999743680600690974820088259500835476425248210316811940531001461110843018882905980244224665863289680302200661044654995645601940772598946114921) (((1287 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G031082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G031082P03AtanSeries_exact : atser q11EdgeS004G031082P03AtanRatio = q11EdgeS004G031082P03AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G031082P03AtanRatio q11EdgeS004G031082P03AtanDown q11EdgeS004G031082P03AtanUp q11EdgeS004G031082P03AtanH0 q11EdgeS004G031082P03AtanP6 q11EdgeS004G031082P03AtanSeries
    q11EdgeS004G031082P03AtanDown_exact q11EdgeS004G031082P03AtanUp_exact q11EdgeS004G031082P03AtanH0_exact q11EdgeS004G031082P03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G031082P03AtanDown = N3.frac (6948293555) (549755813888) := rfl
  have hBridge5 : q11EdgeS004G031082P03AtanUp = N3.frac (13896587111) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G031082P03AtanH0 = N3.frac (249637819353724975512505318789694172052632314619824516729190798146358558991852409094224212016178310817587820506897514351) (((99 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_4481cf8a924443fa
  have hBridge7 : q11EdgeS004G031082P03AtanP6 = N3.frac (12663037746881850179672382158680960491226428166229922687200759860557924402142841970876860797751670923743531523681640625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_35bb4495063e55c6
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (6948293555 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6948293555 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS004G031082P03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((99 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt14 : (((99 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt15 : (6948293555 : Int) * (249637819353724975512505318789694172052632314619824516729190798146358558991852409094224212016178310817587820506897514351 : Int) * (((99 * 2 ^ 429 : Nat) : Int) : Int) = (1734556851299741512596073528449652416094366232457658964820426103125649122162175391620621480076965312784632233874572832010573307805 : Int) * 549755813888 * ((99 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G031082P03AtanDown * q11EdgeS004G031082P03AtanH0) = N3.frac (1734556851299741512596073528449652416094366232457658964820426103125649122162175391620621480076965312784632233874572832010573307805) (((99 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (6948293555 : Int) * (12663037746881850179672382158680960491226428166229922687200759860557924402142841970876860797751670923743531523681640625 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (87986503563380880949893204964659905082398224873085840455625320730217324827586337055627189579650093569928076558936473426513671875 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS004G031082P03AtanDown * q11EdgeS004G031082P03AtanP6) = N3.frac (87986503563380880949893204964659905082398224873085840455625320730217324827586337055627189579650093569928076558936473426513671875) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (87986503563380880949893204964659905082398224873085840455625320730217324827586337055627189579650093569928076558936473426513671875 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (87986503563380880949893204964659905082398224873085840455625320730217324827586337055627189579650093569928076558936473426513671875 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS004G031082P03AtanDown * q11EdgeS004G031082P03AtanP6) / (13 : Rat)) = N3.frac (87986503563380880949893204964659905082398224873085840455625320730217324827586337055627189579650093569928076558936473426513671875) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((99 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((1287 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt32 : ((1734556851299741512596073528449652416094366232457658964820426103125649122162175391620621480076965312784632233874572832010573307805 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (87986503563380880949893204964659905082398224873085840455625320730217324827586337055627189579650093569928076558936473426513671875 : Int) * ((99 * 2 ^ 429 : Nat) : Int)) * (((1287 * 2 ^ 507 : Nat) : Int) : Int) = (6815089330158559022946125017475713704525760618499473372305724526491940821988400161937185164613156639592279331297217424528302681835798267394614712814621335 : Int) * ((99 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS004G031082P03AtanDown * q11EdgeS004G031082P03AtanH0) - ((q11EdgeS004G031082P03AtanDown * q11EdgeS004G031082P03AtanP6) / (13 : Rat))) = N3.frac (6815089330158559022946125017475713704525760618499473372305724526491940821988400161937185164613156639592279331297217424528302681835798267394614712814621335) (((1287 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((99 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((1287 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt37 : ((1734556851299741512596073528449652416094366232457658964820426103125649122162175391620621480076965312784632233874572832010573307805 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (87986503563380880949893204964659905082398224873085840455625320730217324827586337055627189579650093569928076558936473426513671875 : Int) * ((99 * 2 ^ 429 : Nat) : Int)) * (((1287 * 2 ^ 507 : Nat) : Int) : Int) = (6815089330158559022946142438803419253940188697354056374966930841340465692984810375750689747643472501687016345480754195246829527594956936816353162521652585 : Int) * ((99 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS004G031082P03AtanDown * q11EdgeS004G031082P03AtanH0) + ((q11EdgeS004G031082P03AtanDown * q11EdgeS004G031082P03AtanP6) / (13 : Rat))) = N3.frac (6815089330158559022946142438803419253940188697354056374966930841340465692984810375750689747643472501687016345480754195246829527594956936816353162521652585) (((1287 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((13896587111 : Int) * 549755813888 - (6948293555 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS004G031082P03AtanUp - q11EdgeS004G031082P03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((1287 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((1287 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt47 : ((6815089330158559022946142438803419253940188697354056374966930841340465692984810375750689747643472501687016345480754195246829527594956936816353162521652585 : Int) * 1099511627776 + (1 : Int) * ((1287 * 2 ^ 507 : Nat) : Int)) * (((1287 * 2 ^ 507 : Nat) : Int) : Int) = (6815089330648999743680600690974820088259500835476425248210316811940531001461110843018882905980244224665863289680302200661044654995645601940772598946114921 : Int) * ((1287 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS004G031082P03AtanDown * q11EdgeS004G031082P03AtanH0) + ((q11EdgeS004G031082P03AtanDown * q11EdgeS004G031082P03AtanP6) / (13 : Rat))) + (q11EdgeS004G031082P03AtanUp - q11EdgeS004G031082P03AtanDown)) = N3.frac (6815089330648999743680600690974820088259500835476425248210316811940531001461110843018882905980244224665863289680302200661044654995645601940772598946114921) (((1287 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS004G031082P03AtanSeries.lo = N3.frac (6815089330158559022946125017475713704525760618499473372305724526491940821988400161937185164613156639592279331297217424528302681835798267394614712814621335) (((1287 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_007707287f95799b
  have hBridge52 : q11EdgeS004G031082P03AtanSeries.hi = N3.frac (6815089330648999743680600690974820088259500835476425248210316811940531001461110843018882905980244224665863289680302200661044654995645601940772598946114921) (((1287 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_264310ac6f249d92
  have hInt53 : (((1287 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt54 : (((1287 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt55 : (6815089330158559022946125017475713704525760618499473372305724526491940821988400161937185164613156639592279331297217424528302681835798267394614712814621335 : Int) * ((1287 * 2 ^ 507 : Nat) : Int) = (6815089330158559022946125017475713704525760618499473372305724526491940821988400161937185164613156639592279331297217424528302681835798267394614712814621335 : Int) * ((1287 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS004G031082P03AtanDown * q11EdgeS004G031082P03AtanH0) - ((q11EdgeS004G031082P03AtanDown * q11EdgeS004G031082P03AtanP6) / (13 : Rat))) = q11EdgeS004G031082P03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((1287 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt58 : (((1287 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt59 : (6815089330648999743680600690974820088259500835476425248210316811940531001461110843018882905980244224665863289680302200661044654995645601940772598946114921 : Int) * ((1287 * 2 ^ 507 : Nat) : Int) = (6815089330648999743680600690974820088259500835476425248210316811940531001461110843018882905980244224665863289680302200661044654995645601940772598946114921 : Int) * ((1287 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS004G031082P03AtanDown * q11EdgeS004G031082P03AtanH0) + ((q11EdgeS004G031082P03AtanDown * q11EdgeS004G031082P03AtanP6) / (13 : Rat))) + (q11EdgeS004G031082P03AtanUp - q11EdgeS004G031082P03AtanDown)) = q11EdgeS004G031082P03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_a1387096f434abe1 : q11EdgeS004G031082P03AtanShifted.lo = N3.frac (168714533720759913347003848569140600281416875839137359786084764807536098145828325636538840533896038401454334241551397539516128893033986301565184721157142224366204064967811) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G031082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_84ec19558f34e90e : q11EdgeS004G031082P03AtanShifted.hi = N3.frac (168714533720993773706803100577903668104270075337730472373939223153686277293850514856917898627182365788571164275956383407667388526077411418296796116089811178314240796840829) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G031082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G031082P03AtanShifted_exact : atanS q11EdgeS004G031082P03AtanReduced = q11EdgeS004G031082P03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G031082P03AtanReduced q11EdgeS004G031082P03AtanRatio q11EdgeS004G031082P03AtanIndex q11EdgeS004G031082P03AtanSeries q11EdgeS004G031082P03AtanShifted
    q11EdgeS004G031082P03AtanIndex_exact q11EdgeS004G031082P03AtanRatio_exact q11EdgeS004G031082P03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 3).lo = N3.frac (643501108793284386802) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 3).hi = N3.frac (643501108793284386803) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G031082P03AtanSeries.lo = N3.frac (6815089330158559022946125017475713704525760618499473372305724526491940821988400161937185164613156639592279331297217424528302681835798267394614712814621335) (((1287 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_007707287f95799b
  have hBridge9 : q11EdgeS004G031082P03AtanSeries.hi = N3.frac (6815089330648999743680600690974820088259500835476425248210316811940531001461110843018882905980244224665863289680302200661044654995645601940772598946114921) (((1287 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_264310ac6f249d92
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((1287 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt12 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt13 : ((643501108793284386802 : Int) * ((1287 * 2 ^ 507 : Nat) : Int) + (6815089330158559022946125017475713704525760618499473372305724526491940821988400161937185164613156639592279331297217424528302681835798267394614712814621335 : Int) * 1000000000000000000000) * (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) = (168714533720759913347003848569140600281416875839137359786084764807536098145828325636538840533896038401454334241551397539516128893033986301565184721157142224366204064967811 : Int) * 1000000000000000000000 * ((1287 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 3).lo + q11EdgeS004G031082P03AtanSeries.lo) = N3.frac (168714533720759913347003848569140600281416875839137359786084764807536098145828325636538840533896038401454334241551397539516128893033986301565184721157142224366204064967811) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((1287 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt17 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt18 : ((643501108793284386803 : Int) * ((1287 * 2 ^ 507 : Nat) : Int) + (6815089330648999743680600690974820088259500835476425248210316811940531001461110843018882905980244224665863289680302200661044654995645601940772598946114921 : Int) * 1000000000000000000000) * (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) = (168714533720993773706803100577903668104270075337730472373939223153686277293850514856917898627182365788571164275956383407667388526077411418296796116089811178314240796840829 : Int) * 1000000000000000000000 * ((1287 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 3).hi + q11EdgeS004G031082P03AtanSeries.hi) = N3.frac (168714533720993773706803100577903668104270075337730472373939223153686277293850514856917898627182365788571164275956383407667388526077411418296796116089811178314240796840829) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G031082P03AtanShifted.lo = N3.frac (168714533720759913347003848569140600281416875839137359786084764807536098145828325636538840533896038401454334241551397539516128893033986301565184721157142224366204064967811) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a1387096f434abe1
  have hBridge21 : q11EdgeS004G031082P03AtanShifted.hi = N3.frac (168714533720993773706803100577903668104270075337730472373939223153686277293850514856917898627182365788571164275956383407667388526077411418296796116089811178314240796840829) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_84ec19558f34e90e
  have hInt22 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt23 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt24 : (168714533720759913347003848569140600281416875839137359786084764807536098145828325636538840533896038401454334241551397539516128893033986301565184721157142224366204064967811 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) = (168714533720759913347003848569140600281416875839137359786084764807536098145828325636538840533896038401454334241551397539516128893033986301565184721157142224366204064967811 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 3).lo + q11EdgeS004G031082P03AtanSeries.lo) = q11EdgeS004G031082P03AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt27 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt28 : (168714533720993773706803100577903668104270075337730472373939223153686277293850514856917898627182365788571164275956383407667388526077411418296796116089811178314240796840829 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) = (168714533720993773706803100577903668104270075337730472373939223153686277293850514856917898627182365788571164275956383407667388526077411418296796116089811178314240796840829 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 3).hi + q11EdgeS004G031082P03AtanSeries.hi) = q11EdgeS004G031082P03AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G031082P03AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_c9619680b3458277 : q11EdgeS004G031082P03AtanPositive.lo = N3.frac (235187757337538887599924170415842817263500446668615903147262338067585645735319087064967668262115334955825404257767338244296709120751064017792485621818513042937937630407811) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G031082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_bea9b4a581367dd7 : q11EdgeS004G031082P03AtanPositive.hi = N3.frac (235187757337772747961009083347568023326925843170327033346476299072810966602111111487598839452317194615932581157657992645850431877107529238097358311054940084306516908364669) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G031082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G031082P03AtanPositive_exact : atanP q11EdgeS004G031082P03AtanMagnitude = q11EdgeS004G031082P03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G031082P03AtanMagnitude q11EdgeS004G031082P03AtanReduced q11EdgeS004G031082P03AtanShifted q11EdgeS004G031082P03AtanPositive
    q11EdgeS004G031082P03AtanReduced_exact q11EdgeS004G031082P03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G031082P03AtanMagnitude = N3.frac (1957990131641071016919) (1507529490662500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1507529490662500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1507529490662499999999 rfl
  have hInt7 : (1 : Int) * 1507529490662500000000 < (1957990131641071016919 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 450460640978571016918 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G031082P03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G031082P03AtanShifted.lo = N3.frac (168714533720759913347003848569140600281416875839137359786084764807536098145828325636538840533896038401454334241551397539516128893033986301565184721157142224366204064967811) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a1387096f434abe1
  have hBridge24 : q11EdgeS004G031082P03AtanShifted.hi = N3.frac (168714533720993773706803100577903668104270075337730472373939223153686277293850514856917898627182365788571164275956383407667388526077411418296796116089811178314240796840829) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_84ec19558f34e90e
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt32 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt33 : ((157079632679489661923 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) - (168714533720993773706803100577903668104270075337730472373939223153686277293850514856917898627182365788571164275956383407667388526077411418296796116089811178314240796840829 : Int) * 100000000000000000000) * (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) = (235187757337538887599924170415842817263500446668615903147262338067585645735319087064967668262115334955825404257767338244296709120751064017792485621818513042937937630407811 : Int) * 100000000000000000000 * ((613689422607421875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G031082P03AtanShifted.hi) = N3.frac (235187757337538887599924170415842817263500446668615903147262338067585645735319087064967668262115334955825404257767338244296709120751064017792485621818513042937937630407811) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt42 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt43 : ((314159265358979323847 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) - (168714533720759913347003848569140600281416875839137359786084764807536098145828325636538840533896038401454334241551397539516128893033986301565184721157142224366204064967811 : Int) * 200000000000000000000) * (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) = (235187757337772747961009083347568023326925843170327033346476299072810966602111111487598839452317194615932581157657992645850431877107529238097358311054940084306516908364669 : Int) * 200000000000000000000 * ((613689422607421875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G031082P03AtanShifted.lo) = N3.frac (235187757337772747961009083347568023326925843170327033346476299072810966602111111487598839452317194615932581157657992645850431877107529238097358311054940084306516908364669) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G031082P03AtanPositive.lo = N3.frac (235187757337538887599924170415842817263500446668615903147262338067585645735319087064967668262115334955825404257767338244296709120751064017792485621818513042937937630407811) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c9619680b3458277
  have hBridge46 : q11EdgeS004G031082P03AtanPositive.hi = N3.frac (235187757337772747961009083347568023326925843170327033346476299072810966602111111487598839452317194615932581157657992645850431877107529238097358311054940084306516908364669) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_bea9b4a581367dd7
  have hInt47 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt48 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt49 : (235187757337538887599924170415842817263500446668615903147262338067585645735319087064967668262115334955825404257767338244296709120751064017792485621818513042937937630407811 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) = (235187757337538887599924170415842817263500446668615903147262338067585645735319087064967668262115334955825404257767338244296709120751064017792485621818513042937937630407811 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G031082P03AtanShifted.hi) = q11EdgeS004G031082P03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt52 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt53 : (235187757337772747961009083347568023326925843170327033346476299072810966602111111487598839452317194615932581157657992645850431877107529238097358311054940084306516908364669 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) = (235187757337772747961009083347568023326925843170327033346476299072810966602111111487598839452317194615932581157657992645850431877107529238097358311054940084306516908364669 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G031082P03AtanShifted.lo) = q11EdgeS004G031082P03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G031082P03AtanValue_exact : atanI q11EdgeS004G031082P03AtanArgument = q11EdgeS004G031082P03AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G031082P03AtanArgument q11EdgeS004G031082P03AtanMagnitude q11EdgeS004G031082P03AtanPositive q11EdgeS004G031082P03AtanValue
    q11EdgeS004G031082P03AtanMagnitude_exact q11EdgeS004G031082P03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G031082P03AtanArgument = N3.frac (1957990131641071016919) (1507529490662500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1507529490662500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1507529490662499999999 rfl
  have hInt7 : (0 : Int) * 1507529490662500000000 ≤ (1957990131641071016919 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1957990131641071016919 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G031082P03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G031082P03AtanPositive.lo = N3.frac (235187757337538887599924170415842817263500446668615903147262338067585645735319087064967668262115334955825404257767338244296709120751064017792485621818513042937937630407811) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c9619680b3458277
  have hBridge10 : q11EdgeS004G031082P03AtanPositive.hi = N3.frac (235187757337772747961009083347568023326925843170327033346476299072810966602111111487598839452317194615932581157657992645850431877107529238097358311054940084306516908364669) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_bea9b4a581367dd7
  have hInt11 : 0 < ((613689422607421875 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt12 : (1005676027343 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) ≤ (235187757337538887599924170415842817263500446668615903147262338067585645735319087064967668262115334955825404257767338244296709120751064017792485621818513042937937630407811 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 244679418806785413430131712842141314126262070932214130050698438102113246917064261845698775793020724208187174553717110895030443407212509165406135005154785354056547314958336 rfl
  have hInt13 : (235187757337538887599924170415842817263500446668615903147262338067585645735319087064967668262115334955825404257767338244296709120751064017792485621818513042937937630407811 : Int) * 1099511627776 < ((1005676027343 : Int)+1) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 12452765785642234684307687781462208145638460882814213703268602348309372466042192752370597304112982472305450108890909819621815453539108318702374211613214645943452685041663 rfl
  have hBridge14 : (rdn q11EdgeS004G031082P03AtanPositive.lo) = N3.frac (1005676027343) 1099511627776 := root129_rdn_cert (1005676027343 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((613689422607421875 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt16 : ((1005676027345 : Int)-1) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) < (235187757337772747961009083347568023326925843170327033346476299072810966602111111487598839452317194615932581157657992645850431877107529238097358311054940084306516908364669 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 244679420503113508232105982944420597788982273791599206856613185550088663715503415463791419602639181346453367353301941534488709825401909208088116557817078040904242397446143 rfl
  have hInt17 : (235187757337772747961009083347568023326925843170327033346476299072810966602111111487598839452317194615932581157657992645850431877107529238097358311054940084306516908364669 : Int) * 1099511627776 ≤ (1005676027345 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 12452764089314139882333417679182924482918258023429136897353854900333955667603039134277953494494525334039257309306079180163549035349708276020392658950921959095757602553856 rfl
  have hBridge18 : (rup q11EdgeS004G031082P03AtanPositive.hi) = N3.frac (1005676027345) 1099511627776 := root129_rup_cert (1005676027345 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G031082P03AtanValue.lo = N3.frac (1005676027343) (1099511627776) := rfl
  have hBridge20 : q11EdgeS004G031082P03AtanValue.hi = N3.frac (1005676027345) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1005676027343 : Int) * 1099511627776 = (1005676027343 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G031082P03AtanPositive.lo) = q11EdgeS004G031082P03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1005676027345 : Int) * 1099511627776 = (1005676027345 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G031082P03AtanPositive.hi) = q11EdgeS004G031082P03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G031082P03 : EV := ⟨⟨((190053325921 : Rat) / 1099511627776), ((190053325925 : Rat) / 1099511627776)⟩, ⟨((960376964585 : Rat) / 2199023255552), ((480188482293 : Rat) / 1099511627776)⟩, ⟨((1005676027343 : Rat) / 1099511627776), ((1005676027345 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS004G031082P03AtU_exact : edge q11EdgeS004G031082P03U q11EdgeS004G031082Y = q11EdgeS004G031082P03 := by
  refine q11Edge082_exact q11EdgeS004G031082P03U q11EdgeS004G031082Y q11EdgeS004G031082P03LogArgument q11EdgeS004G031082P03AtanArgument q11EdgeS004G031082P03LogValue q11EdgeS004G031082P03AtanValue q11EdgeS004G031082P03
    q11EdgeS004G031082P03LogArgument_exact q11EdgeS004G031082P03AtanArgument_exact q11EdgeS004G031082P03LogValue_exact q11EdgeS004G031082P03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G031082P03U = N3.frac (1957990131641071016919) (1596697456603365561250) := rfl
  have hBridge5 : q11EdgeS004G031082Y = N3.frac (1206023592530000000) (1277357965282692449) := rfl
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
  have hInt17 : 0 < (1596697456603365561250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1596697456603365561249 rfl
  have hInt18 : (0 : Int) * 1596697456603365561250 ≤ (1957990131641071016919 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1957990131641071016919 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G031082P03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1277357965282692449 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1277357965282692448 rfl
  have hInt22 : (0 : Int) * 1277357965282692449 ≤ (1206023592530000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1206023592530000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G031082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G031082P03LogValue.lo = N3.frac (960376964585) (1099511627776) := rfl
  have hBridge25 : q11EdgeS004G031082P03LogValue.hi = N3.frac (480188482293) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (960376964585 : Int) * (2199023255552 : Int) = (960376964585 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G031082P03LogValue.lo) = N3.frac (960376964585) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (480188482293 : Int) * (1099511627776 : Int) = (480188482293 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G031082P03LogValue.hi) = N3.frac (480188482293) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G031082P03AtanValue.lo = N3.frac (1005676027343) (1099511627776) := rfl
  have hBridge37 : q11EdgeS004G031082P03AtanValue.hi = N3.frac (1005676027345) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((960376964585 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1238646290967 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G031082P03LogValue.lo) - (1 : Rat)) = N3.frac (-1238646290967) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1596697456603365561250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (3511174839151531176499934658560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1957990131641071016919 : Int) * (-1238646290967 : Int) * (3511174839151531176499934658560000 : Int) = (-2425257214307200684030162253870673 : Int) * 1596697456603365561250 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS004G031082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G031082P03LogValue.lo) - (1 : Rat))) = N3.frac (-2425257214307200684030162253870673) (3511174839151531176499934658560000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1277357965282692449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (844032413257579609735561216 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (1206023592530000000 : Int) * (1005676027343 : Int) * (844032413257579609735561216 : Int) = (728887629457634237108046875 : Int) * 1277357965282692449 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS004G031082Y * q11EdgeS004G031082P03AtanValue.lo) = N3.frac (728887629457634237108046875) (844032413257579609735561216) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (3511174839151531176499934658560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (844032413257579609735561216 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (3511174839151531176499934658560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-2425257214307200684030162253870673 : Int) * 844032413257579609735561216 + (728887629457634237108046875 : Int) * 3511174839151531176499934658560000) * (3511174839151531176499934658560000 : Int) = (606915324236557742339312746129327 : Int) * 3511174839151531176499934658560000 * 844032413257579609735561216 := rfl
  have hBridge57 : ((q11EdgeS004G031082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G031082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS004G031082Y * q11EdgeS004G031082P03AtanValue.lo)) = N3.frac (606915324236557742339312746129327) (3511174839151531176499934658560000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((480188482293 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-619323145483 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G031082P03LogValue.hi) - (1 : Rat)) = N3.frac (-619323145483) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1596697456603365561250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (1755587419575765588249967329280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (1957990131641071016919 : Int) * (-619323145483 : Int) * (1755587419575765588249967329280000 : Int) = (-1212628607152621346949260591426877 : Int) * 1596697456603365561250 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS004G031082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G031082P03LogValue.hi) - (1 : Rat))) = N3.frac (-1212628607152621346949260591426877) (1755587419575765588249967329280000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1277357965282692449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (10972421372348534926562295808 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (1206023592530000000 : Int) * (1005676027345 : Int) * (10972421372348534926562295808 : Int) = (9475539182968089201037890625 : Int) * 1277357965282692449 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS004G031082Y * q11EdgeS004G031082P03AtanValue.hi) = N3.frac (9475539182968089201037890625) (10972421372348534926562295808) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1755587419575765588249967329280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (10972421372348534926562295808 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1755587419575765588249967329280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-1212628607152621346949260591426877 : Int) * 10972421372348534926562295808 + (9475539182968089201037890625 : Int) * 1755587419575765588249967329280000) * (1755587419575765588249967329280000 : Int) = (303457662122272925216801908573123 : Int) * 1755587419575765588249967329280000 * 10972421372348534926562295808 := rfl
  have hBridge77 : ((q11EdgeS004G031082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G031082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS004G031082Y * q11EdgeS004G031082P03AtanValue.hi)) = N3.frac (303457662122272925216801908573123) (1755587419575765588249967329280000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (3511174839151531176499934658560000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (190053325921 : Int) * 3511174839151531176499934658560000 ≤ (606915324236557742339312746129327 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2655721972978693915293440647626752 rfl
  have hInt80 : (606915324236557742339312746129327 : Int) * 1099511627776 < ((190053325921 : Int)+1) * 3511174839151531176499934658560000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 855452866172837261206494010933247 rfl
  have hBridge81 : (rdn ((q11EdgeS004G031082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G031082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS004G031082Y * q11EdgeS004G031082P03AtanValue.lo))) = N3.frac (190053325921) 1099511627776 := root129_rdn_cert (190053325921 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1755587419575765588249967329280000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((190053325925 : Int)-1) * 1755587419575765588249967329280000 < (303457662122272925216801908573123 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 452607594564358586174330999144447 rfl
  have hInt84 : (303457662122272925216801908573123 : Int) * 1099511627776 ≤ (190053325925 : Int) * 1755587419575765588249967329280000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1302979825011407002075636330135552 rfl
  have hBridge85 : (rup ((q11EdgeS004G031082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G031082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS004G031082Y * q11EdgeS004G031082P03AtanValue.hi))) = N3.frac (190053325925) 1099511627776 := root129_rup_cert (190053325925 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G031082P03.g.lo = N3.frac (190053325921) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (190053325921 : Int) * 1099511627776 = (190053325921 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G031082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G031082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS004G031082Y * q11EdgeS004G031082P03AtanValue.lo))) = q11EdgeS004G031082P03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G031082P03.g.hi = N3.frac (190053325925) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (190053325925 : Int) * 1099511627776 = (190053325925 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G031082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G031082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS004G031082Y * q11EdgeS004G031082P03AtanValue.hi))) = q11EdgeS004G031082P03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G031082P03.l.lo = N3.frac (960376964585) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (960376964585 : Int) * 2199023255552 = (960376964585 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G031082P03LogValue.lo) = q11EdgeS004G031082P03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G031082P03.l.hi = N3.frac (480188482293) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (480188482293 : Int) * 1099511627776 = (480188482293 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G031082P03LogValue.hi) = q11EdgeS004G031082P03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G031082P03.a.lo = N3.frac (1005676027343) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1005676027343 : Int) * 1099511627776 = (1005676027343 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS004G031082P03AtanValue.lo = q11EdgeS004G031082P03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G031082P03.a.hi = N3.frac (1005676027345) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1005676027345 : Int) * 1099511627776 = (1005676027345 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS004G031082P03AtanValue.hi = q11EdgeS004G031082P03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G031082P03_exact : edge (q11EdgeS004G031082X - pinnedEdge 3) q11EdgeS004G031082Y = q11EdgeS004G031082P03 := by
  rw [q11EdgeS004G031082P03U_exact]
  exact q11EdgeS004G031082P03AtU_exact

end Li2Lean.P0.Q11Data
end
