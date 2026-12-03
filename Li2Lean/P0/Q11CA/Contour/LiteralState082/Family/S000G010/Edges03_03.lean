/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S000G010.Coordinates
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
def q11EdgeS000G010082P03U : Rat := ((2226687150623113727199 : Rat) / 1250081075047582911250)
def q11EdgeS000G010082P03LogArgument : Rat := ((4958667123821368090181164552723829792385601 : Rat) / 1562702694192120618696323320943025376562500)
def q11EdgeS000G010082P03AtanArgument : Rat := ((2226687150623113727199 : Rat) / 23053352712500000000)
theorem q11EdgeS000G010082P03U_exact : q11EdgeS000G010082X - pinnedEdge 3 = q11EdgeS000G010082P03U := by
  have hBridge1 : q11EdgeS000G010082X = N3.frac (12031951290111412186921) (5000324300190331645000) := rfl
  have hBridge2 : pinnedEdge 3 = N3.frac (20) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5000324300190331645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1250081075047582911250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12031951290111412186921 : Int) * 32 - (20 : Int) * 5000324300190331645000) * (1250081075047582911250 : Int) = (2226687150623113727199 : Int) * 5000324300190331645000 * 32 := rfl
  have hBridge7 : (q11EdgeS000G010082X - pinnedEdge 3) = N3.frac (2226687150623113727199) (1250081075047582911250) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G010082P03U = N3.frac (2226687150623113727199) (1250081075047582911250) := rfl
  have hInt9 : (1250081075047582911250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1250081075047582911250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2226687150623113727199 : Int) * 1250081075047582911250 = (2226687150623113727199 : Int) * 1250081075047582911250 := rfl
  have hBridge12 : (q11EdgeS000G010082X - pinnedEdge 3) = q11EdgeS000G010082P03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G010082P03LogArgument_exact : q11EdgeS000G010082P03U ^ 2 + q11EdgeS000G010082Y ^ 2 = q11EdgeS000G010082P03LogArgument := by
  have hBridge1 : q11EdgeS000G010082P03U = N3.frac (2226687150623113727199) (1250081075047582911250) := rfl
  have hInt2 : (1250081075047582911250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1250081075047582911250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1562702694192120618696323320943025376562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2226687150623113727199 : Int) * (2226687150623113727199 : Int) * (1562702694192120618696323320943025376562500 : Int) = (4958135666750081159073508302723829792385601 : Int) * 1250081075047582911250 * 1250081075047582911250 := rfl
  have hBridge6 : (q11EdgeS000G010082P03U * q11EdgeS000G010082P03U) = N3.frac (4958135666750081159073508302723829792385601) (1562702694192120618696323320943025376562500) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G010082P03U ^ 2) = (q11EdgeS000G010082P03U * q11EdgeS000G010082P03U) := pow_two q11EdgeS000G010082P03U
  have hBridge8 : (q11EdgeS000G010082P03U ^ 2) = N3.frac (4958135666750081159073508302723829792385601) (1562702694192120618696323320943025376562500) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G010082Y = N3.frac (18442682170000000) (1000064860038066329) := rfl
  have hInt10 : (1000064860038066329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1000064860038066329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1000129724282957195965646925403536241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (18442682170000000 : Int) * (18442682170000000 : Int) * (1000129724282957195965646925403536241 : Int) = (340132525623635908900000000000000 : Int) * 1000064860038066329 * 1000064860038066329 := rfl
  have hBridge14 : (q11EdgeS000G010082Y * q11EdgeS000G010082Y) = N3.frac (340132525623635908900000000000000) (1000129724282957195965646925403536241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS000G010082Y ^ 2) = (q11EdgeS000G010082Y * q11EdgeS000G010082Y) := pow_two q11EdgeS000G010082Y
  have hBridge16 : (q11EdgeS000G010082Y ^ 2) = N3.frac (340132525623635908900000000000000) (1000129724282957195965646925403536241) := hBridge15.trans hBridge14
  have hInt17 : (1562702694192120618696323320943025376562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1000129724282957195965646925403536241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1562702694192120618696323320943025376562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((4958135666750081159073508302723829792385601 : Int) * 1000129724282957195965646925403536241 + (340132525623635908900000000000000 : Int) * 1562702694192120618696323320943025376562500) * (1562702694192120618696323320943025376562500 : Int) = (4958667123821368090181164552723829792385601 : Int) * 1562702694192120618696323320943025376562500 * 1000129724282957195965646925403536241 := rfl
  have hBridge21 : ((q11EdgeS000G010082P03U ^ 2) + (q11EdgeS000G010082Y ^ 2)) = N3.frac (4958667123821368090181164552723829792385601) (1562702694192120618696323320943025376562500) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G010082P03LogArgument = N3.frac (4958667123821368090181164552723829792385601) (1562702694192120618696323320943025376562500) := rfl
  have hInt23 : (1562702694192120618696323320943025376562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1562702694192120618696323320943025376562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4958667123821368090181164552723829792385601 : Int) * 1562702694192120618696323320943025376562500 = (4958667123821368090181164552723829792385601 : Int) * 1562702694192120618696323320943025376562500 := rfl
  have hBridge26 : ((q11EdgeS000G010082P03U ^ 2) + (q11EdgeS000G010082Y ^ 2)) = q11EdgeS000G010082P03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G010082P03AtanArgument_exact : q11EdgeS000G010082P03U / q11EdgeS000G010082Y = q11EdgeS000G010082P03AtanArgument := by
  have hBridge1 : q11EdgeS000G010082P03U = N3.frac (2226687150623113727199) (1250081075047582911250) := rfl
  have hBridge2 : q11EdgeS000G010082Y = N3.frac (18442682170000000) (1000064860038066329) := rfl
  have hInt3 : (1250081075047582911250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1000064860038066329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (23053352712500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (18442682170000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (2226687150623113727199 : Int) * 1000064860038066329 * (23053352712500000000 : Int) = (2226687150623113727199 : Int) * 1250081075047582911250 * (18442682170000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G010082P03U / q11EdgeS000G010082Y) = N3.frac (2226687150623113727199) (23053352712500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G010082P03AtanArgument = N3.frac (2226687150623113727199) (23053352712500000000) := rfl
  have hInt10 : (23053352712500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (23053352712500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2226687150623113727199 : Int) * 23053352712500000000 = (2226687150623113727199 : Int) * 23053352712500000000 := rfl
  have hBridge13 : (q11EdgeS000G010082P03U / q11EdgeS000G010082Y) = q11EdgeS000G010082P03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G010082P03LogK : Int := 2
def q11EdgeS000G010082P03LogDown : Rat := ((872224797009 : Rat) / 1099511627776)
def q11EdgeS000G010082P03LogUp : Rat := ((436112398505 : Rat) / 549755813888)
def q11EdgeS000G010082P03LogY : Rat := ((-227286830767 : Rat) / 1971736424785)
theorem q11EdgeS000G010082P03LogK_exact : logRed q11EdgeS000G010082P03LogArgument = q11EdgeS000G010082P03LogK := by
  have hBridge1 : q11EdgeS000G010082P03LogArgument = N3.frac (4958667123821368090181164552723829792385601) (1562702694192120618696323320943025376562500) := rfl
  have hInt2 : (1562702694192120618696323320943025376562500 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (754784861531989313813235768646307500849401 : Int) * 4958667123821368090181164552723829792385601 + (-2395034508065296463819020998790273195360238 : Int) * 1562702694192120618696323320943025376562500 = 1 := rfl
  have hBridge4 : q11EdgeS000G010082P03LogArgument.num = (4958667123821368090181164552723829792385601 : Int) ∧ q11EdgeS000G010082P03LogArgument.den = (1562702694192120618696323320943025376562500 : Nat) := N3.canonical hInt2 (754784861531989313813235768646307500849401) (-2395034508065296463819020998790273195360238) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 141 ≤ 4958667123821368090181164552723829792385601 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (4958667123821368090181164552723829792385601 : Nat) < 2 ^ (141 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 4958667123821368090181164552723829792385601 = 141 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1562702694192120618696323320943025376562500 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1562702694192120618696323320943025376562500 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1562702694192120618696323320943025376562500 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (1562702694192120618696323320943025376562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3125405388384241237392646641886050753125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4958667123821368090181164552723829792385601 : Int) * 1 * (3125405388384241237392646641886050753125000 : Int) = (4958667123821368090181164552723829792385601 : Int) * 1562702694192120618696323320943025376562500 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS000G010082P03LogArgument / pow2z (1 : Int)) = N3.frac (4958667123821368090181164552723829792385601) (3125405388384241237392646641886050753125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (3125405388384241237392646641886050753125000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3125405388384241237392646641886050753124999 rfl
  have hInt41 : (4 : Int) * 3125405388384241237392646641886050753125000 < (4958667123821368090181164552723829792385601 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2374379817927139320972907090627286364656802 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS000G010082P03LogArgument / pow2z (1 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (141 : Int) - 140 = 1 := rfl
  have he : (Nat.log2 q11EdgeS000G010082P03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G010082P03LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 4958667123821368090181164552723829792385601 : Int) - (Nat.log2 1562702694192120618696323320943025376562500 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS000G010082P03LogArgument (1) he hBridge42
theorem q11EdgeS000G010082P03LogDown_exact : rdn (q11EdgeS000G010082P03LogArgument / pow2z q11EdgeS000G010082P03LogK) = q11EdgeS000G010082P03LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G010082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G010082P03LogK]
  have hBridge8 : pow2z q11EdgeS000G010082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G010082P03LogArgument = N3.frac (4958667123821368090181164552723829792385601) (1562702694192120618696323320943025376562500) := rfl
  have hInt10 : (1562702694192120618696323320943025376562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6250810776768482474785293283772101506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4958667123821368090181164552723829792385601 : Int) * 1 * (6250810776768482474785293283772101506250000 : Int) = (4958667123821368090181164552723829792385601 : Int) * 1562702694192120618696323320943025376562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G010082P03LogArgument / pow2z q11EdgeS000G010082P03LogK) = N3.frac (4958667123821368090181164552723829792385601) (6250810776768482474785293283772101506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6250810776768482474785293283772101506250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (872224797009 : Int) * 6250810776768482474785293283772101506250000 ≤ (4958667123821368090181164552723829792385601 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3609334727780204804036799504406890967803376 rfl
  have hInt18 : (4958667123821368090181164552723829792385601 : Int) * 1099511627776 < ((872224797009 : Int)+1) * 6250810776768482474785293283772101506250000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2641476048988277670748493779365210538446623 rfl
  have hBridge19 : (rdn (q11EdgeS000G010082P03LogArgument / pow2z q11EdgeS000G010082P03LogK)) = N3.frac (872224797009) 1099511627776 := root129_rdn_cert (872224797009 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G010082P03LogDown = N3.frac (872224797009) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (872224797009 : Int) * 1099511627776 = (872224797009 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G010082P03LogArgument / pow2z q11EdgeS000G010082P03LogK)) = q11EdgeS000G010082P03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G010082P03LogUp_exact : rup (q11EdgeS000G010082P03LogArgument / pow2z q11EdgeS000G010082P03LogK) = q11EdgeS000G010082P03LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G010082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G010082P03LogK]
  have hBridge8 : pow2z q11EdgeS000G010082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G010082P03LogArgument = N3.frac (4958667123821368090181164552723829792385601) (1562702694192120618696323320943025376562500) := rfl
  have hInt10 : (1562702694192120618696323320943025376562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6250810776768482474785293283772101506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4958667123821368090181164552723829792385601 : Int) * 1 * (6250810776768482474785293283772101506250000 : Int) = (4958667123821368090181164552723829792385601 : Int) * 1562702694192120618696323320943025376562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G010082P03LogArgument / pow2z q11EdgeS000G010082P03LogK) = N3.frac (4958667123821368090181164552723829792385601) (6250810776768482474785293283772101506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6250810776768482474785293283772101506250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((872224797010 : Int)-1) * 6250810776768482474785293283772101506250000 < (4958667123821368090181164552723829792385601 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3609334727780204804036799504406890967803375 rfl
  have hInt18 : (4958667123821368090181164552723829792385601 : Int) * 1099511627776 ≤ (872224797010 : Int) * 6250810776768482474785293283772101506250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2641476048988277670748493779365210538446624 rfl
  have hBridge19 : (rup (q11EdgeS000G010082P03LogArgument / pow2z q11EdgeS000G010082P03LogK)) = N3.frac (872224797010) 1099511627776 := root129_rup_cert (872224797010 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G010082P03LogUp = N3.frac (436112398505) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (872224797010 : Int) * 549755813888 = (436112398505 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G010082P03LogArgument / pow2z q11EdgeS000G010082P03LogK)) = q11EdgeS000G010082P03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G010082P03LogY_exact : logCoordinate q11EdgeS000G010082P03LogDown = q11EdgeS000G010082P03LogY := by
  have hBridge1 : q11EdgeS000G010082P03LogDown = N3.frac (872224797009) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((872224797009 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-227286830767 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS000G010082P03LogDown - (1 : Rat)) = N3.frac (-227286830767) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((872224797009 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1971736424785 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS000G010082P03LogDown + (1 : Rat)) = N3.frac (1971736424785) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1971736424785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1971736424785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-227286830767 : Int) * 1099511627776 * (1971736424785 : Int) = (-227286830767 : Int) * 1099511627776 * (1971736424785 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G010082P03LogDown - (1 : Rat)) / (q11EdgeS000G010082P03LogDown + (1 : Rat))) = N3.frac (-227286830767) (1971736424785) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G010082P03LogDown = ((q11EdgeS000G010082P03LogDown - (1 : Rat)) / (q11EdgeS000G010082P03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G010082P03LogDown = N3.frac (-227286830767) (1971736424785) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G010082P03LogY = N3.frac (-227286830767) (1971736424785) := rfl
  have hInt23 : (1971736424785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1971736424785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-227286830767 : Int) * 1971736424785 = (-227286830767 : Int) * 1971736424785 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G010082P03LogDown = q11EdgeS000G010082P03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G010082P03LogH0 : Rat := ((618239276533553394802262327530468613810758846344092551327956673107856006671757779965933692018807558584883465501565556294095612 : Rat) / 615491173020817981265040043589194917044408330092691578917123563498169338962159799503517066049477500042531414476892915595703125)
def q11EdgeS000G010082P03LogH1 : Rat := ((53196681521684236796967697381948695396874188525667114513037661719652896660203906400287691602061440583 : Rat) / 158315745403931608815963408663087035042981904861334988623205503729816514869759274092785629725583203125)
def q11EdgeS000G010082P03LogH2 : Rat := ((8222456726170062138255235348717611170309702636876472508522730559438628424672 : Rat) / 40721746048427485367593553861025000959525954208279406938776020053957858703125)
def q11EdgeS000G010082P03LogH3 : Rat := ((1511973861109487659103862577903723324325172931080623 : Rat) / 10474388362330499577926257735244258684073131930683125)
def q11EdgeS000G010082P03LogH4 : Rat := ((43230123548024235665533076 : Rat) / 384886708353569462267326275)
def q11EdgeS000G010082P03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G010082P03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G010082P03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G010082P03LogP1 : Rat := ((51659303440106897808289 : Rat) / 3887744528823933962296225)
def q11EdgeS000G010082P03LogP2 : Rat := ((2668683631917040366230956223569736991797107521 : Rat) / 15114557521400432291379881291838757119874649250625)
def q11EdgeS000G010082P03LogP3 : Rat := ((137862337526848933617122356697367154368123877509816451005364578041569 : Rat) / 58761538309419170804608302829761906146502098424645608858262655200516390625)
def q11EdgeS000G010082P03LogP4 : Rat := ((7121872327261925390494559111933273309606323881047688796380669482572123728671399022034765441 : Rat) / 228449849067722379243814442515277106844129732844639233222518764400889631846694479210368874062890625)
def q11EdgeS000G010082P03LogP5 : Rat := ((367910963615724100648897300401059999776251173456371557995215656827963165348073497837576297211179311482805100540449 : Rat) / 888154650823691170656623439522647787942869163192917141294550596678455034577431168114743241052637085198458029548186025390625)
def q11EdgeS000G010082P03LogP6 : Rat := ((19006024108366819746398501471992274990205213629907239996695654176626781844321828864517269740511260699220196162585254800802084287491981761 : Rat) / 3452918384489336822067185985104490678741914824846102984685833126887153298483180563314046312272142804938185139150137033677734617866041659277587890625)
theorem q11EdgeS000G010082P03LogH6_exact : hsum (q11EdgeS000G010082P03LogY ^ 2) 6 0 = q11EdgeS000G010082P03LogH6 := by
  have hBridge1 : q11EdgeS000G010082P03LogY = N3.frac (-227286830767) (1971736424785) := rfl
  have hInt2 : (1971736424785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1971736424785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3887744528823933962296225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-227286830767 : Int) * (-227286830767 : Int) * (3887744528823933962296225 : Int) = (51659303440106897808289 : Int) * 1971736424785 * 1971736424785 := rfl
  have hBridge6 : (q11EdgeS000G010082P03LogY * q11EdgeS000G010082P03LogY) = N3.frac (51659303440106897808289) (3887744528823933962296225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G010082P03LogY ^ 2) = (q11EdgeS000G010082P03LogY * q11EdgeS000G010082P03LogY) := pow_two q11EdgeS000G010082P03LogY
  have hBridge8 : (q11EdgeS000G010082P03LogY ^ 2) = N3.frac (51659303440106897808289) (3887744528823933962296225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G010082P03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G010082P03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G010082P03LogH5_exact : hsum (q11EdgeS000G010082P03LogY ^ 2) 5 1 = q11EdgeS000G010082P03LogH5 := by
  have hBridge1 : q11EdgeS000G010082P03LogY = N3.frac (-227286830767) (1971736424785) := rfl
  have hInt2 : (1971736424785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1971736424785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3887744528823933962296225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-227286830767 : Int) * (-227286830767 : Int) * (3887744528823933962296225 : Int) = (51659303440106897808289 : Int) * 1971736424785 * 1971736424785 := rfl
  have hBridge6 : (q11EdgeS000G010082P03LogY * q11EdgeS000G010082P03LogY) = N3.frac (51659303440106897808289) (3887744528823933962296225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G010082P03LogY ^ 2) = (q11EdgeS000G010082P03LogY * q11EdgeS000G010082P03LogY) := pow_two q11EdgeS000G010082P03LogY
  have hBridge8 : (q11EdgeS000G010082P03LogY ^ 2) = N3.frac (51659303440106897808289) (3887744528823933962296225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G010082P03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G010082P03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3887744528823933962296225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (51659303440106897808289 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3887744528823933962296225 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G010082P03LogY ^ 2) * q11EdgeS000G010082P03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G010082P03LogY ^ 2) * q11EdgeS000G010082P03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G010082P03LogY ^ 2) * q11EdgeS000G010082P03LogH6)) = q11EdgeS000G010082P03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G010082P03LogY ^ 2) 5 0 q11EdgeS000G010082P03LogH6 q11EdgeS000G010082P03LogH5 q11EdgeS000G010082P03LogH6_exact hBridge32
theorem q11EdgeS000G010082P03LogH4_exact : hsum (q11EdgeS000G010082P03LogY ^ 2) 4 2 = q11EdgeS000G010082P03LogH4 := by
  have hBridge1 : q11EdgeS000G010082P03LogY = N3.frac (-227286830767) (1971736424785) := rfl
  have hInt2 : (1971736424785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1971736424785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3887744528823933962296225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-227286830767 : Int) * (-227286830767 : Int) * (3887744528823933962296225 : Int) = (51659303440106897808289 : Int) * 1971736424785 * 1971736424785 := rfl
  have hBridge6 : (q11EdgeS000G010082P03LogY * q11EdgeS000G010082P03LogY) = N3.frac (51659303440106897808289) (3887744528823933962296225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G010082P03LogY ^ 2) = (q11EdgeS000G010082P03LogY * q11EdgeS000G010082P03LogY) := pow_two q11EdgeS000G010082P03LogY
  have hBridge8 : (q11EdgeS000G010082P03LogY ^ 2) = N3.frac (51659303440106897808289) (3887744528823933962296225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G010082P03LogH4 = N3.frac (43230123548024235665533076) (384886708353569462267326275) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G010082P03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3887744528823933962296225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (42765189817063273585258475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (51659303440106897808289 : Int) * (1 : Int) * (42765189817063273585258475 : Int) = (51659303440106897808289 : Int) * 3887744528823933962296225 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G010082P03LogY ^ 2) * q11EdgeS000G010082P03LogH5) = N3.frac (51659303440106897808289) (42765189817063273585258475) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (42765189817063273585258475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (384886708353569462267326275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 42765189817063273585258475 + (51659303440106897808289 : Int) * 9) * (384886708353569462267326275 : Int) = (43230123548024235665533076 : Int) * 9 * 42765189817063273585258475 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G010082P03LogY ^ 2) * q11EdgeS000G010082P03LogH5)) = N3.frac (43230123548024235665533076) (384886708353569462267326275) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (384886708353569462267326275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (384886708353569462267326275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (43230123548024235665533076 : Int) * 384886708353569462267326275 = (43230123548024235665533076 : Int) * 384886708353569462267326275 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G010082P03LogY ^ 2) * q11EdgeS000G010082P03LogH5)) = q11EdgeS000G010082P03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G010082P03LogY ^ 2) 4 1 q11EdgeS000G010082P03LogH5 q11EdgeS000G010082P03LogH4 q11EdgeS000G010082P03LogH5_exact hBridge32
theorem q11EdgeS000G010082P03LogH3_exact : hsum (q11EdgeS000G010082P03LogY ^ 2) 3 3 = q11EdgeS000G010082P03LogH3 := by
  have hBridge1 : q11EdgeS000G010082P03LogY = N3.frac (-227286830767) (1971736424785) := rfl
  have hInt2 : (1971736424785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1971736424785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3887744528823933962296225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-227286830767 : Int) * (-227286830767 : Int) * (3887744528823933962296225 : Int) = (51659303440106897808289 : Int) * 1971736424785 * 1971736424785 := rfl
  have hBridge6 : (q11EdgeS000G010082P03LogY * q11EdgeS000G010082P03LogY) = N3.frac (51659303440106897808289) (3887744528823933962296225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G010082P03LogY ^ 2) = (q11EdgeS000G010082P03LogY * q11EdgeS000G010082P03LogY) := pow_two q11EdgeS000G010082P03LogY
  have hBridge8 : (q11EdgeS000G010082P03LogY ^ 2) = N3.frac (51659303440106897808289) (3887744528823933962296225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G010082P03LogH3 = N3.frac (1511973861109487659103862577903723324325172931080623) (10474388362330499577926257735244258684073131930683125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G010082P03LogH4 = N3.frac (43230123548024235665533076) (384886708353569462267326275) := rfl
  have hInt19 : (3887744528823933962296225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (384886708353569462267326275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1496341194618642796846608247892036954867590275811875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (51659303440106897808289 : Int) * (43230123548024235665533076 : Int) * (1496341194618642796846608247892036954867590275811875 : Int) = (2233238070120694608179190001669481351083236466964 : Int) * 3887744528823933962296225 * 384886708353569462267326275 := rfl
  have hBridge23 : ((q11EdgeS000G010082P03LogY ^ 2) * q11EdgeS000G010082P03LogH4) = N3.frac (2233238070120694608179190001669481351083236466964) (1496341194618642796846608247892036954867590275811875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1496341194618642796846608247892036954867590275811875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (10474388362330499577926257735244258684073131930683125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1496341194618642796846608247892036954867590275811875 + (2233238070120694608179190001669481351083236466964 : Int) * 7) * (10474388362330499577926257735244258684073131930683125 : Int) = (1511973861109487659103862577903723324325172931080623 : Int) * 7 * 1496341194618642796846608247892036954867590275811875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G010082P03LogY ^ 2) * q11EdgeS000G010082P03LogH4)) = N3.frac (1511973861109487659103862577903723324325172931080623) (10474388362330499577926257735244258684073131930683125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (10474388362330499577926257735244258684073131930683125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (10474388362330499577926257735244258684073131930683125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1511973861109487659103862577903723324325172931080623 : Int) * 10474388362330499577926257735244258684073131930683125 = (1511973861109487659103862577903723324325172931080623 : Int) * 10474388362330499577926257735244258684073131930683125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G010082P03LogY ^ 2) * q11EdgeS000G010082P03LogH4)) = q11EdgeS000G010082P03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G010082P03LogY ^ 2) 3 2 q11EdgeS000G010082P03LogH4 q11EdgeS000G010082P03LogH3 q11EdgeS000G010082P03LogH4_exact hBridge32
theorem q11EdgeS000G010082P03LogH2_exact : hsum (q11EdgeS000G010082P03LogY ^ 2) 2 4 = q11EdgeS000G010082P03LogH2 := by
  have hBridge1 : q11EdgeS000G010082P03LogY = N3.frac (-227286830767) (1971736424785) := rfl
  have hInt2 : (1971736424785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1971736424785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3887744528823933962296225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-227286830767 : Int) * (-227286830767 : Int) * (3887744528823933962296225 : Int) = (51659303440106897808289 : Int) * 1971736424785 * 1971736424785 := rfl
  have hBridge6 : (q11EdgeS000G010082P03LogY * q11EdgeS000G010082P03LogY) = N3.frac (51659303440106897808289) (3887744528823933962296225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G010082P03LogY ^ 2) = (q11EdgeS000G010082P03LogY * q11EdgeS000G010082P03LogY) := pow_two q11EdgeS000G010082P03LogY
  have hBridge8 : (q11EdgeS000G010082P03LogY ^ 2) = N3.frac (51659303440106897808289) (3887744528823933962296225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G010082P03LogH2 = N3.frac (8222456726170062138255235348717611170309702636876472508522730559438628424672) (40721746048427485367593553861025000959525954208279406938776020053957858703125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G010082P03LogH3 = N3.frac (1511973861109487659103862577903723324325172931080623) (10474388362330499577926257735244258684073131930683125) := rfl
  have hInt19 : (3887744528823933962296225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (10474388362330499577926257735244258684073131930683125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (40721746048427485367593553861025000959525954208279406938776020053957858703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (51659303440106897808289 : Int) * (1511973861109487659103862577903723324325172931080623 : Int) * (40721746048427485367593553861025000959525954208279406938776020053957858703125 : Int) = (78107516484565064736524576512610978404511795220591120767526548647056684047 : Int) * 3887744528823933962296225 * 10474388362330499577926257735244258684073131930683125 := rfl
  have hBridge23 : ((q11EdgeS000G010082P03LogY ^ 2) * q11EdgeS000G010082P03LogH3) = N3.frac (78107516484565064736524576512610978404511795220591120767526548647056684047) (40721746048427485367593553861025000959525954208279406938776020053957858703125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (40721746048427485367593553861025000959525954208279406938776020053957858703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (40721746048427485367593553861025000959525954208279406938776020053957858703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 40721746048427485367593553861025000959525954208279406938776020053957858703125 + (78107516484565064736524576512610978404511795220591120767526548647056684047 : Int) * 5) * (40721746048427485367593553861025000959525954208279406938776020053957858703125 : Int) = (8222456726170062138255235348717611170309702636876472508522730559438628424672 : Int) * 5 * 40721746048427485367593553861025000959525954208279406938776020053957858703125 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G010082P03LogY ^ 2) * q11EdgeS000G010082P03LogH3)) = N3.frac (8222456726170062138255235348717611170309702636876472508522730559438628424672) (40721746048427485367593553861025000959525954208279406938776020053957858703125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (40721746048427485367593553861025000959525954208279406938776020053957858703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (40721746048427485367593553861025000959525954208279406938776020053957858703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8222456726170062138255235348717611170309702636876472508522730559438628424672 : Int) * 40721746048427485367593553861025000959525954208279406938776020053957858703125 = (8222456726170062138255235348717611170309702636876472508522730559438628424672 : Int) * 40721746048427485367593553861025000959525954208279406938776020053957858703125 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G010082P03LogY ^ 2) * q11EdgeS000G010082P03LogH3)) = q11EdgeS000G010082P03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G010082P03LogY ^ 2) 2 3 q11EdgeS000G010082P03LogH3 q11EdgeS000G010082P03LogH2 q11EdgeS000G010082P03LogH3_exact hBridge32
theorem q11EdgeS000G010082P03LogH1_exact : hsum (q11EdgeS000G010082P03LogY ^ 2) 1 5 = q11EdgeS000G010082P03LogH1 := by
  have hBridge1 : q11EdgeS000G010082P03LogY = N3.frac (-227286830767) (1971736424785) := rfl
  have hInt2 : (1971736424785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1971736424785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3887744528823933962296225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-227286830767 : Int) * (-227286830767 : Int) * (3887744528823933962296225 : Int) = (51659303440106897808289 : Int) * 1971736424785 * 1971736424785 := rfl
  have hBridge6 : (q11EdgeS000G010082P03LogY * q11EdgeS000G010082P03LogY) = N3.frac (51659303440106897808289) (3887744528823933962296225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G010082P03LogY ^ 2) = (q11EdgeS000G010082P03LogY * q11EdgeS000G010082P03LogY) := pow_two q11EdgeS000G010082P03LogY
  have hBridge8 : (q11EdgeS000G010082P03LogY ^ 2) = N3.frac (51659303440106897808289) (3887744528823933962296225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G010082P03LogH1 = N3.frac (53196681521684236796967697381948695396874188525667114513037661719652896660203906400287691602061440583) (158315745403931608815963408663087035042981904861334988623205503729816514869759274092785629725583203125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G010082P03LogH2 = N3.frac (8222456726170062138255235348717611170309702636876472508522730559438628424672) (40721746048427485367593553861025000959525954208279406938776020053957858703125) := rfl
  have hInt19 : (3887744528823933962296225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (40721746048427485367593553861025000959525954208279406938776020053957858703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (158315745403931608815963408663087035042981904861334988623205503729816514869759274092785629725583203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (51659303440106897808289 : Int) * (8222456726170062138255235348717611170309702636876472508522730559438628424672 : Int) * (158315745403931608815963408663087035042981904861334988623205503729816514869759274092785629725583203125 : Int) = (424766387040367191646561160919683715880220238555451638635827143047391703617481702692481693533706208 : Int) * 3887744528823933962296225 * 40721746048427485367593553861025000959525954208279406938776020053957858703125 := rfl
  have hBridge23 : ((q11EdgeS000G010082P03LogY ^ 2) * q11EdgeS000G010082P03LogH2) = N3.frac (424766387040367191646561160919683715880220238555451638635827143047391703617481702692481693533706208) (158315745403931608815963408663087035042981904861334988623205503729816514869759274092785629725583203125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (158315745403931608815963408663087035042981904861334988623205503729816514869759274092785629725583203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (158315745403931608815963408663087035042981904861334988623205503729816514869759274092785629725583203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 158315745403931608815963408663087035042981904861334988623205503729816514869759274092785629725583203125 + (424766387040367191646561160919683715880220238555451638635827143047391703617481702692481693533706208 : Int) * 3) * (158315745403931608815963408663087035042981904861334988623205503729816514869759274092785629725583203125 : Int) = (53196681521684236796967697381948695396874188525667114513037661719652896660203906400287691602061440583 : Int) * 3 * 158315745403931608815963408663087035042981904861334988623205503729816514869759274092785629725583203125 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G010082P03LogY ^ 2) * q11EdgeS000G010082P03LogH2)) = N3.frac (53196681521684236796967697381948695396874188525667114513037661719652896660203906400287691602061440583) (158315745403931608815963408663087035042981904861334988623205503729816514869759274092785629725583203125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (158315745403931608815963408663087035042981904861334988623205503729816514869759274092785629725583203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (158315745403931608815963408663087035042981904861334988623205503729816514869759274092785629725583203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (53196681521684236796967697381948695396874188525667114513037661719652896660203906400287691602061440583 : Int) * 158315745403931608815963408663087035042981904861334988623205503729816514869759274092785629725583203125 = (53196681521684236796967697381948695396874188525667114513037661719652896660203906400287691602061440583 : Int) * 158315745403931608815963408663087035042981904861334988623205503729816514869759274092785629725583203125 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G010082P03LogY ^ 2) * q11EdgeS000G010082P03LogH2)) = q11EdgeS000G010082P03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G010082P03LogY ^ 2) 1 4 q11EdgeS000G010082P03LogH2 q11EdgeS000G010082P03LogH1 q11EdgeS000G010082P03LogH2_exact hBridge32
theorem q11EdgeS000G010082P03LogH0_exact : hsum (q11EdgeS000G010082P03LogY ^ 2) 0 6 = q11EdgeS000G010082P03LogH0 := by
  have hBridge1 : q11EdgeS000G010082P03LogY = N3.frac (-227286830767) (1971736424785) := rfl
  have hInt2 : (1971736424785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1971736424785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3887744528823933962296225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-227286830767 : Int) * (-227286830767 : Int) * (3887744528823933962296225 : Int) = (51659303440106897808289 : Int) * 1971736424785 * 1971736424785 := rfl
  have hBridge6 : (q11EdgeS000G010082P03LogY * q11EdgeS000G010082P03LogY) = N3.frac (51659303440106897808289) (3887744528823933962296225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G010082P03LogY ^ 2) = (q11EdgeS000G010082P03LogY * q11EdgeS000G010082P03LogY) := pow_two q11EdgeS000G010082P03LogY
  have hBridge8 : (q11EdgeS000G010082P03LogY ^ 2) = N3.frac (51659303440106897808289) (3887744528823933962296225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G010082P03LogH0 = N3.frac (618239276533553394802262327530468613810758846344092551327956673107856006671757779965933692018807558584883465501565556294095612) (615491173020817981265040043589194917044408330092691578917123563498169338962159799503517066049477500042531414476892915595703125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G010082P03LogH1 = N3.frac (53196681521684236796967697381948695396874188525667114513037661719652896660203906400287691602061440583) (158315745403931608815963408663087035042981904861334988623205503729816514869759274092785629725583203125) := rfl
  have hInt19 : (3887744528823933962296225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (158315745403931608815963408663087035042981904861334988623205503729816514869759274092785629725583203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (615491173020817981265040043589194917044408330092691578917123563498169338962159799503517066049477500042531414476892915595703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (51659303440106897808289 : Int) * (53196681521684236796967697381948695396874188525667114513037661719652896660203906400287691602061440583 : Int) * (615491173020817981265040043589194917044408330092691578917123563498169338962159799503517066049477500042531414476892915595703125 : Int) = (2748103512735413537222283941273696766350516251400972410833109609686667709597980462416625969330058542352051024672640698392487 : Int) * 3887744528823933962296225 * 158315745403931608815963408663087035042981904861334988623205503729816514869759274092785629725583203125 := rfl
  have hBridge23 : ((q11EdgeS000G010082P03LogY ^ 2) * q11EdgeS000G010082P03LogH1) = N3.frac (2748103512735413537222283941273696766350516251400972410833109609686667709597980462416625969330058542352051024672640698392487) (615491173020817981265040043589194917044408330092691578917123563498169338962159799503517066049477500042531414476892915595703125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (615491173020817981265040043589194917044408330092691578917123563498169338962159799503517066049477500042531414476892915595703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (615491173020817981265040043589194917044408330092691578917123563498169338962159799503517066049477500042531414476892915595703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 615491173020817981265040043589194917044408330092691578917123563498169338962159799503517066049477500042531414476892915595703125 + (2748103512735413537222283941273696766350516251400972410833109609686667709597980462416625969330058542352051024672640698392487 : Int) * 1) * (615491173020817981265040043589194917044408330092691578917123563498169338962159799503517066049477500042531414476892915595703125 : Int) = (618239276533553394802262327530468613810758846344092551327956673107856006671757779965933692018807558584883465501565556294095612 : Int) * 1 * 615491173020817981265040043589194917044408330092691578917123563498169338962159799503517066049477500042531414476892915595703125 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G010082P03LogY ^ 2) * q11EdgeS000G010082P03LogH1)) = N3.frac (618239276533553394802262327530468613810758846344092551327956673107856006671757779965933692018807558584883465501565556294095612) (615491173020817981265040043589194917044408330092691578917123563498169338962159799503517066049477500042531414476892915595703125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (615491173020817981265040043589194917044408330092691578917123563498169338962159799503517066049477500042531414476892915595703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (615491173020817981265040043589194917044408330092691578917123563498169338962159799503517066049477500042531414476892915595703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (618239276533553394802262327530468613810758846344092551327956673107856006671757779965933692018807558584883465501565556294095612 : Int) * 615491173020817981265040043589194917044408330092691578917123563498169338962159799503517066049477500042531414476892915595703125 = (618239276533553394802262327530468613810758846344092551327956673107856006671757779965933692018807558584883465501565556294095612 : Int) * 615491173020817981265040043589194917044408330092691578917123563498169338962159799503517066049477500042531414476892915595703125 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G010082P03LogY ^ 2) * q11EdgeS000G010082P03LogH1)) = q11EdgeS000G010082P03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G010082P03LogY ^ 2) 0 5 q11EdgeS000G010082P03LogH1 q11EdgeS000G010082P03LogH0 q11EdgeS000G010082P03LogH1_exact hBridge32
theorem q11EdgeS000G010082P03LogP0_exact : (q11EdgeS000G010082P03LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G010082P03LogP0 := by
  have hBridge1 : q11EdgeS000G010082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G010082P03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G010082P03LogP1_exact : (q11EdgeS000G010082P03LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G010082P03LogP1 := by
  have hBridge1 : q11EdgeS000G010082P03LogP1 = N3.frac (51659303440106897808289) (3887744528823933962296225) := rfl
  have hBridge2 : q11EdgeS000G010082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G010082P03LogY = N3.frac (-227286830767) (1971736424785) := rfl
  have hInt4 : (1971736424785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1971736424785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3887744528823933962296225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-227286830767 : Int) * (-227286830767 : Int) * (3887744528823933962296225 : Int) = (51659303440106897808289 : Int) * 1971736424785 * 1971736424785 := rfl
  have hBridge8 : (q11EdgeS000G010082P03LogY * q11EdgeS000G010082P03LogY) = N3.frac (51659303440106897808289) (3887744528823933962296225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G010082P03LogY ^ 2) = (q11EdgeS000G010082P03LogY * q11EdgeS000G010082P03LogY) := pow_two q11EdgeS000G010082P03LogY
  have hBridge10 : (q11EdgeS000G010082P03LogY ^ 2) = N3.frac (51659303440106897808289) (3887744528823933962296225) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3887744528823933962296225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3887744528823933962296225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (51659303440106897808289 : Int) * (3887744528823933962296225 : Int) = (51659303440106897808289 : Int) * 1 * 3887744528823933962296225 := rfl
  have hBridge15 : (q11EdgeS000G010082P03LogP0 * (q11EdgeS000G010082P03LogY ^ 2)) = N3.frac (51659303440106897808289) (3887744528823933962296225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3887744528823933962296225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3887744528823933962296225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (51659303440106897808289 : Int) * 3887744528823933962296225 = (51659303440106897808289 : Int) * 3887744528823933962296225 := rfl
  have hBridge19 : (q11EdgeS000G010082P03LogP0 * (q11EdgeS000G010082P03LogY ^ 2)) = q11EdgeS000G010082P03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G010082P03LogY ^ 2) 0 q11EdgeS000G010082P03LogP0 q11EdgeS000G010082P03LogP1 q11EdgeS000G010082P03LogP0_exact hBridge19
theorem q11EdgeS000G010082P03LogP2_exact : (q11EdgeS000G010082P03LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G010082P03LogP2 := by
  have hBridge1 : q11EdgeS000G010082P03LogP2 = N3.frac (2668683631917040366230956223569736991797107521) (15114557521400432291379881291838757119874649250625) := rfl
  have hBridge2 : q11EdgeS000G010082P03LogP1 = N3.frac (51659303440106897808289) (3887744528823933962296225) := rfl
  have hBridge3 : q11EdgeS000G010082P03LogY = N3.frac (-227286830767) (1971736424785) := rfl
  have hInt4 : (1971736424785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1971736424785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3887744528823933962296225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-227286830767 : Int) * (-227286830767 : Int) * (3887744528823933962296225 : Int) = (51659303440106897808289 : Int) * 1971736424785 * 1971736424785 := rfl
  have hBridge8 : (q11EdgeS000G010082P03LogY * q11EdgeS000G010082P03LogY) = N3.frac (51659303440106897808289) (3887744528823933962296225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G010082P03LogY ^ 2) = (q11EdgeS000G010082P03LogY * q11EdgeS000G010082P03LogY) := pow_two q11EdgeS000G010082P03LogY
  have hBridge10 : (q11EdgeS000G010082P03LogY ^ 2) = N3.frac (51659303440106897808289) (3887744528823933962296225) := hBridge9.trans hBridge8
  have hInt11 : (3887744528823933962296225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3887744528823933962296225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (15114557521400432291379881291838757119874649250625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (51659303440106897808289 : Int) * (51659303440106897808289 : Int) * (15114557521400432291379881291838757119874649250625 : Int) = (2668683631917040366230956223569736991797107521 : Int) * 3887744528823933962296225 * 3887744528823933962296225 := rfl
  have hBridge15 : (q11EdgeS000G010082P03LogP1 * (q11EdgeS000G010082P03LogY ^ 2)) = N3.frac (2668683631917040366230956223569736991797107521) (15114557521400432291379881291838757119874649250625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (15114557521400432291379881291838757119874649250625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (15114557521400432291379881291838757119874649250625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2668683631917040366230956223569736991797107521 : Int) * 15114557521400432291379881291838757119874649250625 = (2668683631917040366230956223569736991797107521 : Int) * 15114557521400432291379881291838757119874649250625 := rfl
  have hBridge19 : (q11EdgeS000G010082P03LogP1 * (q11EdgeS000G010082P03LogY ^ 2)) = q11EdgeS000G010082P03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G010082P03LogY ^ 2) 1 q11EdgeS000G010082P03LogP1 q11EdgeS000G010082P03LogP2 q11EdgeS000G010082P03LogP1_exact hBridge19
theorem q11EdgeS000G010082P03LogP3_exact : (q11EdgeS000G010082P03LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G010082P03LogP3 := by
  have hBridge1 : q11EdgeS000G010082P03LogP3 = N3.frac (137862337526848933617122356697367154368123877509816451005364578041569) (58761538309419170804608302829761906146502098424645608858262655200516390625) := rfl
  have hBridge2 : q11EdgeS000G010082P03LogP2 = N3.frac (2668683631917040366230956223569736991797107521) (15114557521400432291379881291838757119874649250625) := rfl
  have hBridge3 : q11EdgeS000G010082P03LogY = N3.frac (-227286830767) (1971736424785) := rfl
  have hInt4 : (1971736424785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1971736424785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3887744528823933962296225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-227286830767 : Int) * (-227286830767 : Int) * (3887744528823933962296225 : Int) = (51659303440106897808289 : Int) * 1971736424785 * 1971736424785 := rfl
  have hBridge8 : (q11EdgeS000G010082P03LogY * q11EdgeS000G010082P03LogY) = N3.frac (51659303440106897808289) (3887744528823933962296225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G010082P03LogY ^ 2) = (q11EdgeS000G010082P03LogY * q11EdgeS000G010082P03LogY) := pow_two q11EdgeS000G010082P03LogY
  have hBridge10 : (q11EdgeS000G010082P03LogY ^ 2) = N3.frac (51659303440106897808289) (3887744528823933962296225) := hBridge9.trans hBridge8
  have hInt11 : (15114557521400432291379881291838757119874649250625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3887744528823933962296225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (58761538309419170804608302829761906146502098424645608858262655200516390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2668683631917040366230956223569736991797107521 : Int) * (51659303440106897808289 : Int) * (58761538309419170804608302829761906146502098424645608858262655200516390625 : Int) = (137862337526848933617122356697367154368123877509816451005364578041569 : Int) * 15114557521400432291379881291838757119874649250625 * 3887744528823933962296225 := rfl
  have hBridge15 : (q11EdgeS000G010082P03LogP2 * (q11EdgeS000G010082P03LogY ^ 2)) = N3.frac (137862337526848933617122356697367154368123877509816451005364578041569) (58761538309419170804608302829761906146502098424645608858262655200516390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (58761538309419170804608302829761906146502098424645608858262655200516390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (58761538309419170804608302829761906146502098424645608858262655200516390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (137862337526848933617122356697367154368123877509816451005364578041569 : Int) * 58761538309419170804608302829761906146502098424645608858262655200516390625 = (137862337526848933617122356697367154368123877509816451005364578041569 : Int) * 58761538309419170804608302829761906146502098424645608858262655200516390625 := rfl
  have hBridge19 : (q11EdgeS000G010082P03LogP2 * (q11EdgeS000G010082P03LogY ^ 2)) = q11EdgeS000G010082P03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G010082P03LogY ^ 2) 2 q11EdgeS000G010082P03LogP2 q11EdgeS000G010082P03LogP3 q11EdgeS000G010082P03LogP2_exact hBridge19
theorem q11EdgeS000G010082P03LogP4_exact : (q11EdgeS000G010082P03LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G010082P03LogP4 := by
  have hBridge1 : q11EdgeS000G010082P03LogP4 = N3.frac (7121872327261925390494559111933273309606323881047688796380669482572123728671399022034765441) (228449849067722379243814442515277106844129732844639233222518764400889631846694479210368874062890625) := rfl
  have hBridge2 : q11EdgeS000G010082P03LogP3 = N3.frac (137862337526848933617122356697367154368123877509816451005364578041569) (58761538309419170804608302829761906146502098424645608858262655200516390625) := rfl
  have hBridge3 : q11EdgeS000G010082P03LogY = N3.frac (-227286830767) (1971736424785) := rfl
  have hInt4 : (1971736424785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1971736424785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3887744528823933962296225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-227286830767 : Int) * (-227286830767 : Int) * (3887744528823933962296225 : Int) = (51659303440106897808289 : Int) * 1971736424785 * 1971736424785 := rfl
  have hBridge8 : (q11EdgeS000G010082P03LogY * q11EdgeS000G010082P03LogY) = N3.frac (51659303440106897808289) (3887744528823933962296225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G010082P03LogY ^ 2) = (q11EdgeS000G010082P03LogY * q11EdgeS000G010082P03LogY) := pow_two q11EdgeS000G010082P03LogY
  have hBridge10 : (q11EdgeS000G010082P03LogY ^ 2) = N3.frac (51659303440106897808289) (3887744528823933962296225) := hBridge9.trans hBridge8
  have hInt11 : (58761538309419170804608302829761906146502098424645608858262655200516390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3887744528823933962296225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (228449849067722379243814442515277106844129732844639233222518764400889631846694479210368874062890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (137862337526848933617122356697367154368123877509816451005364578041569 : Int) * (51659303440106897808289 : Int) * (228449849067722379243814442515277106844129732844639233222518764400889631846694479210368874062890625 : Int) = (7121872327261925390494559111933273309606323881047688796380669482572123728671399022034765441 : Int) * 58761538309419170804608302829761906146502098424645608858262655200516390625 * 3887744528823933962296225 := rfl
  have hBridge15 : (q11EdgeS000G010082P03LogP3 * (q11EdgeS000G010082P03LogY ^ 2)) = N3.frac (7121872327261925390494559111933273309606323881047688796380669482572123728671399022034765441) (228449849067722379243814442515277106844129732844639233222518764400889631846694479210368874062890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (228449849067722379243814442515277106844129732844639233222518764400889631846694479210368874062890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (228449849067722379243814442515277106844129732844639233222518764400889631846694479210368874062890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7121872327261925390494559111933273309606323881047688796380669482572123728671399022034765441 : Int) * 228449849067722379243814442515277106844129732844639233222518764400889631846694479210368874062890625 = (7121872327261925390494559111933273309606323881047688796380669482572123728671399022034765441 : Int) * 228449849067722379243814442515277106844129732844639233222518764400889631846694479210368874062890625 := rfl
  have hBridge19 : (q11EdgeS000G010082P03LogP3 * (q11EdgeS000G010082P03LogY ^ 2)) = q11EdgeS000G010082P03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G010082P03LogY ^ 2) 3 q11EdgeS000G010082P03LogP3 q11EdgeS000G010082P03LogP4 q11EdgeS000G010082P03LogP3_exact hBridge19
theorem q11EdgeS000G010082P03LogP5_exact : (q11EdgeS000G010082P03LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G010082P03LogP5 := by
  have hBridge1 : q11EdgeS000G010082P03LogP5 = N3.frac (367910963615724100648897300401059999776251173456371557995215656827963165348073497837576297211179311482805100540449) (888154650823691170656623439522647787942869163192917141294550596678455034577431168114743241052637085198458029548186025390625) := rfl
  have hBridge2 : q11EdgeS000G010082P03LogP4 = N3.frac (7121872327261925390494559111933273309606323881047688796380669482572123728671399022034765441) (228449849067722379243814442515277106844129732844639233222518764400889631846694479210368874062890625) := rfl
  have hBridge3 : q11EdgeS000G010082P03LogY = N3.frac (-227286830767) (1971736424785) := rfl
  have hInt4 : (1971736424785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1971736424785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3887744528823933962296225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-227286830767 : Int) * (-227286830767 : Int) * (3887744528823933962296225 : Int) = (51659303440106897808289 : Int) * 1971736424785 * 1971736424785 := rfl
  have hBridge8 : (q11EdgeS000G010082P03LogY * q11EdgeS000G010082P03LogY) = N3.frac (51659303440106897808289) (3887744528823933962296225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G010082P03LogY ^ 2) = (q11EdgeS000G010082P03LogY * q11EdgeS000G010082P03LogY) := pow_two q11EdgeS000G010082P03LogY
  have hBridge10 : (q11EdgeS000G010082P03LogY ^ 2) = N3.frac (51659303440106897808289) (3887744528823933962296225) := hBridge9.trans hBridge8
  have hInt11 : (228449849067722379243814442515277106844129732844639233222518764400889631846694479210368874062890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3887744528823933962296225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (888154650823691170656623439522647787942869163192917141294550596678455034577431168114743241052637085198458029548186025390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7121872327261925390494559111933273309606323881047688796380669482572123728671399022034765441 : Int) * (51659303440106897808289 : Int) * (888154650823691170656623439522647787942869163192917141294550596678455034577431168114743241052637085198458029548186025390625 : Int) = (367910963615724100648897300401059999776251173456371557995215656827963165348073497837576297211179311482805100540449 : Int) * 228449849067722379243814442515277106844129732844639233222518764400889631846694479210368874062890625 * 3887744528823933962296225 := rfl
  have hBridge15 : (q11EdgeS000G010082P03LogP4 * (q11EdgeS000G010082P03LogY ^ 2)) = N3.frac (367910963615724100648897300401059999776251173456371557995215656827963165348073497837576297211179311482805100540449) (888154650823691170656623439522647787942869163192917141294550596678455034577431168114743241052637085198458029548186025390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (888154650823691170656623439522647787942869163192917141294550596678455034577431168114743241052637085198458029548186025390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (888154650823691170656623439522647787942869163192917141294550596678455034577431168114743241052637085198458029548186025390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (367910963615724100648897300401059999776251173456371557995215656827963165348073497837576297211179311482805100540449 : Int) * 888154650823691170656623439522647787942869163192917141294550596678455034577431168114743241052637085198458029548186025390625 = (367910963615724100648897300401059999776251173456371557995215656827963165348073497837576297211179311482805100540449 : Int) * 888154650823691170656623439522647787942869163192917141294550596678455034577431168114743241052637085198458029548186025390625 := rfl
  have hBridge19 : (q11EdgeS000G010082P03LogP4 * (q11EdgeS000G010082P03LogY ^ 2)) = q11EdgeS000G010082P03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G010082P03LogY ^ 2) 4 q11EdgeS000G010082P03LogP4 q11EdgeS000G010082P03LogP5 q11EdgeS000G010082P03LogP4_exact hBridge19
theorem q11EdgeS000G010082P03LogP6_exact : (q11EdgeS000G010082P03LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G010082P03LogP6 := by
  have hBridge1 : q11EdgeS000G010082P03LogP6 = N3.frac (19006024108366819746398501471992274990205213629907239996695654176626781844321828864517269740511260699220196162585254800802084287491981761) (3452918384489336822067185985104490678741914824846102984685833126887153298483180563314046312272142804938185139150137033677734617866041659277587890625) := rfl
  have hBridge2 : q11EdgeS000G010082P03LogP5 = N3.frac (367910963615724100648897300401059999776251173456371557995215656827963165348073497837576297211179311482805100540449) (888154650823691170656623439522647787942869163192917141294550596678455034577431168114743241052637085198458029548186025390625) := rfl
  have hBridge3 : q11EdgeS000G010082P03LogY = N3.frac (-227286830767) (1971736424785) := rfl
  have hInt4 : (1971736424785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1971736424785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3887744528823933962296225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-227286830767 : Int) * (-227286830767 : Int) * (3887744528823933962296225 : Int) = (51659303440106897808289 : Int) * 1971736424785 * 1971736424785 := rfl
  have hBridge8 : (q11EdgeS000G010082P03LogY * q11EdgeS000G010082P03LogY) = N3.frac (51659303440106897808289) (3887744528823933962296225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G010082P03LogY ^ 2) = (q11EdgeS000G010082P03LogY * q11EdgeS000G010082P03LogY) := pow_two q11EdgeS000G010082P03LogY
  have hBridge10 : (q11EdgeS000G010082P03LogY ^ 2) = N3.frac (51659303440106897808289) (3887744528823933962296225) := hBridge9.trans hBridge8
  have hInt11 : (888154650823691170656623439522647787942869163192917141294550596678455034577431168114743241052637085198458029548186025390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3887744528823933962296225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3452918384489336822067185985104490678741914824846102984685833126887153298483180563314046312272142804938185139150137033677734617866041659277587890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (367910963615724100648897300401059999776251173456371557995215656827963165348073497837576297211179311482805100540449 : Int) * (51659303440106897808289 : Int) * (3452918384489336822067185985104490678741914824846102984685833126887153298483180563314046312272142804938185139150137033677734617866041659277587890625 : Int) = (19006024108366819746398501471992274990205213629907239996695654176626781844321828864517269740511260699220196162585254800802084287491981761 : Int) * 888154650823691170656623439522647787942869163192917141294550596678455034577431168114743241052637085198458029548186025390625 * 3887744528823933962296225 := rfl
  have hBridge15 : (q11EdgeS000G010082P03LogP5 * (q11EdgeS000G010082P03LogY ^ 2)) = N3.frac (19006024108366819746398501471992274990205213629907239996695654176626781844321828864517269740511260699220196162585254800802084287491981761) (3452918384489336822067185985104490678741914824846102984685833126887153298483180563314046312272142804938185139150137033677734617866041659277587890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3452918384489336822067185985104490678741914824846102984685833126887153298483180563314046312272142804938185139150137033677734617866041659277587890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3452918384489336822067185985104490678741914824846102984685833126887153298483180563314046312272142804938185139150137033677734617866041659277587890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (19006024108366819746398501471992274990205213629907239996695654176626781844321828864517269740511260699220196162585254800802084287491981761 : Int) * 3452918384489336822067185985104490678741914824846102984685833126887153298483180563314046312272142804938185139150137033677734617866041659277587890625 = (19006024108366819746398501471992274990205213629907239996695654176626781844321828864517269740511260699220196162585254800802084287491981761 : Int) * 3452918384489336822067185985104490678741914824846102984685833126887153298483180563314046312272142804938185139150137033677734617866041659277587890625 := rfl
  have hBridge19 : (q11EdgeS000G010082P03LogP5 * (q11EdgeS000G010082P03LogY ^ 2)) = q11EdgeS000G010082P03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G010082P03LogY ^ 2) 5 q11EdgeS000G010082P03LogP5 q11EdgeS000G010082P03LogP6 q11EdgeS000G010082P03LogP5_exact hBridge19
def q11EdgeS000G010082P03LogPositive : QI := ⟨((1269628243943 : Rat) / 1099511627776), ((317407060987 : Rat) / 274877906944)⟩
theorem q11EdgeS000G010082P03LogPositive_exact : logPos q11EdgeS000G010082P03LogArgument q11EdgeS000G010082P03LogK = q11EdgeS000G010082P03LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G010082P03LogArgument q11EdgeS000G010082P03LogK q11EdgeS000G010082P03LogDown q11EdgeS000G010082P03LogUp q11EdgeS000G010082P03LogY q11EdgeS000G010082P03LogH0 q11EdgeS000G010082P03LogP6 q11EdgeS000G010082P03LogPositive
    q11EdgeS000G010082P03LogDown_exact q11EdgeS000G010082P03LogUp_exact q11EdgeS000G010082P03LogY_exact q11EdgeS000G010082P03LogH0_exact q11EdgeS000G010082P03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G010082P03LogDown = N3.frac (872224797009) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G010082P03LogUp = N3.frac (436112398505) (549755813888) := rfl
  have hBridge6 : q11EdgeS000G010082P03LogY = N3.frac (-227286830767) (1971736424785) := rfl
  have hBridge7 : q11EdgeS000G010082P03LogH0 = N3.frac (618239276533553394802262327530468613810758846344092551327956673107856006671757779965933692018807558584883465501565556294095612) (615491173020817981265040043589194917044408330092691578917123563498169338962159799503517066049477500042531414476892915595703125) := rfl
  have hBridge8 : q11EdgeS000G010082P03LogP6 = N3.frac (19006024108366819746398501471992274990205213629907239996695654176626781844321828864517269740511260699220196162585254800802084287491981761) (3452918384489336822067185985104490678741914824846102984685833126887153298483180563314046312272142804938185139150137033677734617866041659277587890625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (872224797009 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 872224797008 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G010082P03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1971736424785 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1971736424784 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-227286830767 : Int) * 1 < (0 : Int) * 1971736424785 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 227286830766 rfl
  have hBridge16 : q11EdgeS000G010082P03LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G010082P03LogY) = N3.frac (227286830767) (1971736424785) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-227286830767) (1971736424785))
  have hInt18 : (1971736424785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (615491173020817981265040043589194917044408330092691578917123563498169338962159799503517066049477500042531414476892915595703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1213586364978793494755771167056419744989636339852635821471725896907959340297755765474917157845629469851160576621717828391966448195751953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-227286830767 : Int) * (618239276533553394802262327530468613810758846344092551327956673107856006671757779965933692018807558584883465501565556294095612 : Int) * (1213586364978793494755771167056419744989636339852635821471725896907959340297755765474917157845629469851160576621717828391966448195751953125 : Int) = (-140517645818994264841580135066157144863411024872857920363862549476573608126608233453532794083022212149222846227870813366972321045961294404 : Int) * 1971736424785 * 615491173020817981265040043589194917044408330092691578917123563498169338962159799503517066049477500042531414476892915595703125 := rfl
  have hBridge22 : (q11EdgeS000G010082P03LogY * q11EdgeS000G010082P03LogH0) = N3.frac (-140517645818994264841580135066157144863411024872857920363862549476573608126608233453532794083022212149222846227870813366972321045961294404) (1213586364978793494755771167056419744989636339852635821471725896907959340297755765474917157845629469851160576621717828391966448195751953125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1213586364978793494755771167056419744989636339852635821471725896907959340297755765474917157845629469851160576621717828391966448195751953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1213586364978793494755771167056419744989636339852635821471725896907959340297755765474917157845629469851160576621717828391966448195751953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-140517645818994264841580135066157144863411024872857920363862549476573608126608233453532794083022212149222846227870813366972321045961294404 : Int) * (1213586364978793494755771167056419744989636339852635821471725896907959340297755765474917157845629469851160576621717828391966448195751953125 : Int) = (-281035291637988529683160270132314289726822049745715840727725098953147216253216466907065588166044424298445692455741626733944642091922588808 : Int) * 1 * 1213586364978793494755771167056419744989636339852635821471725896907959340297755765474917157845629469851160576621717828391966448195751953125 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G010082P03LogY * q11EdgeS000G010082P03LogH0)) = N3.frac (-281035291637988529683160270132314289726822049745715840727725098953147216253216466907065588166044424298445692455741626733944642091922588808) (1213586364978793494755771167056419744989636339852635821471725896907959340297755765474917157845629469851160576621717828391966448195751953125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1971736424785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (3452918384489336822067185985104490678741914824846102984685833126887153298483180563314046312272142804938185139150137033677734617866041659277587890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6808244950507402983498406987335586715550941138467044586864362216047592900897446407364440006931388524159778809194308928126561595289217167323860273339547119140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (227286830767 : Int) * (19006024108366819746398501471992274990205213629907239996695654176626781844321828864517269740511260699220196162585254800802084287491981761 : Int) * (6808244950507402983498406987335586715550941138467044586864362216047592900897446407364440006931388524159778809194308928126561595289217167323860273339547119140625 : Int) = (4319818985071891428457670061807108596030098972901808627037018790047328091970203657013472458660472914601478814074057625119477627312059833381857640687 : Int) * 1971736424785 * 3452918384489336822067185985104490678741914824846102984685833126887153298483180563314046312272142804938185139150137033677734617866041659277587890625 := rfl
  have hBridge32 : ((-q11EdgeS000G010082P03LogY) * q11EdgeS000G010082P03LogP6) = N3.frac (4319818985071891428457670061807108596030098972901808627037018790047328091970203657013472458660472914601478814074057625119477627312059833381857640687) (6808244950507402983498406987335586715550941138467044586864362216047592900897446407364440006931388524159778809194308928126561595289217167323860273339547119140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1971736424785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1971736424785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3887744528823933962296225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-227286830767 : Int) * (-227286830767 : Int) * (3887744528823933962296225 : Int) = (51659303440106897808289 : Int) * 1971736424785 * 1971736424785 := rfl
  have hBridge37 : (q11EdgeS000G010082P03LogY * q11EdgeS000G010082P03LogY) = N3.frac (51659303440106897808289) (3887744528823933962296225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G010082P03LogY ^ 2) = (q11EdgeS000G010082P03LogY * q11EdgeS000G010082P03LogY) := pow_two q11EdgeS000G010082P03LogY
  have hBridge39 : (q11EdgeS000G010082P03LogY ^ 2) = N3.frac (51659303440106897808289) (3887744528823933962296225) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3887744528823933962296225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3887744528823933962296225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3887744528823933962296225 - (51659303440106897808289 : Int) * 1) * (3887744528823933962296225 : Int) = (3836085225383827064487936 : Int) * 1 * 3887744528823933962296225 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G010082P03LogY ^ 2)) = N3.frac (3836085225383827064487936) (3887744528823933962296225) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (6808244950507402983498406987335586715550941138467044586864362216047592900897446407364440006931388524159778809194308928126561595289217167323860273339547119140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3887744528823933962296225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (6717778823120367179698591577724153177369816471387614723662383932925761085751146827775528639580732778704908715810194397881767504245441282048270113177600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3836085225383827064487936 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (4319818985071891428457670061807108596030098972901808627037018790047328091970203657013472458660472914601478814074057625119477627312059833381857640687 : Int) * 3887744528823933962296225 * (6717778823120367179698591577724153177369816471387614723662383932925761085751146827775528639580732778704908715810194397881767504245441282048270113177600000000000 : Int) = (4319818985071891428457670061807108596030098972901808627037018790047328091970203657013472458660472914601478814074057625119477627312059833381857640687 : Int) * 6808244950507402983498406987335586715550941138467044586864362216047592900897446407364440006931388524159778809194308928126561595289217167323860273339547119140625 * (3836085225383827064487936 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G010082P03LogY) * q11EdgeS000G010082P03LogP6) / ((1 : Rat) - (q11EdgeS000G010082P03LogY ^ 2))) = N3.frac (4319818985071891428457670061807108596030098972901808627037018790047328091970203657013472458660472914601478814074057625119477627312059833381857640687) (6717778823120367179698591577724153177369816471387614723662383932925761085751146827775528639580732778704908715810194397881767504245441282048270113177600000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (6717778823120367179698591577724153177369816471387614723662383932925761085751146827775528639580732778704908715810194397881767504245441282048270113177600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (3358889411560183589849295788862076588684908235693807361831191966462880542875573413887764319790366389352454357905097198940883752122720641024135056588800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (4319818985071891428457670061807108596030098972901808627037018790047328091970203657013472458660472914601478814074057625119477627312059833381857640687 : Int) * (3358889411560183589849295788862076588684908235693807361831191966462880542875573413887764319790366389352454357905097198940883752122720641024135056588800000000000 : Int) = (4319818985071891428457670061807108596030098972901808627037018790047328091970203657013472458660472914601478814074057625119477627312059833381857640687 : Int) * 1 * 6717778823120367179698591577724153177369816471387614723662383932925761085751146827775528639580732778704908715810194397881767504245441282048270113177600000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G010082P03LogY) * q11EdgeS000G010082P03LogP6) / ((1 : Rat) - (q11EdgeS000G010082P03LogY ^ 2)))) = N3.frac (4319818985071891428457670061807108596030098972901808627037018790047328091970203657013472458660472914601478814074057625119477627312059833381857640687) (3358889411560183589849295788862076588684908235693807361831191966462880542875573413887764319790366389352454357905097198940883752122720641024135056588800000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS000G010082P03LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS000G010082P03LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS000G010082P03LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G010082P03LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((436112398505 : Int) * 1099511627776 - (872224797009 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS000G010082P03LogUp - q11EdgeS000G010082P03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (872224797009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (872224797009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (872224797009 : Int) = (1 : Int) * 1099511627776 * (872224797009 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G010082P03LogUp - q11EdgeS000G010082P03LogDown) / q11EdgeS000G010082P03LogDown) = N3.frac (1) (872224797009) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (1213586364978793494755771167056419744989636339852635821471725896907959340297755765474917157845629469851160576621717828391966448195751953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (3358889411560183589849295788862076588684908235693807361831191966462880542875573413887764319790366389352454357905097198940883752122720641024135056588800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (155180690814080481851037465445427938397242760489053900116601068850585081080851491721614711574314927188083391335215490591068829348069693615315039614402560000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-281035291637988529683160270132314289726822049745715840727725098953147216253216466907065588166044424298445692455741626733944642091922588808 : Int) * 3358889411560183589849295788862076588684908235693807361831191966462880542875573413887764319790366389352454357905097198940883752122720641024135056588800000000000 - (4319818985071891428457670061807108596030098972901808627037018790047328091970203657013472458660472914601478814074057625119477627312059833381857640687 : Int) * 1213586364978793494755771167056419744989636339852635821471725896907959340297755765474917157845629469851160576621717828391966448195751953125) * (155180690814080481851037465445427938397242760489053900116601068850585081080851491721614711574314927188083391335215490591068829348069693615315039614402560000000000 : Int) = (-35935844335663668918575826978535326684297052622207521183900936936748142138448946254047148343248003704352461915114393082702578243037051941876705166342849823153749 : Int) * 1213586364978793494755771167056419744989636339852635821471725896907959340297755765474917157845629469851160576621717828391966448195751953125 * 3358889411560183589849295788862076588684908235693807361831191966462880542875573413887764319790366389352454357905097198940883752122720641024135056588800000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G010082P03LogY * q11EdgeS000G010082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS000G010082P03LogY) * q11EdgeS000G010082P03LogP6) / ((1 : Rat) - (q11EdgeS000G010082P03LogY ^ 2))))) = N3.frac (-35935844335663668918575826978535326684297052622207521183900936936748142138448946254047148343248003704352461915114393082702578243037051941876705166342849823153749) (155180690814080481851037465445427938397242760489053900116601068850585081080851491721614711574314927188083391335215490591068829348069693615315039614402560000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G010082P03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (155180690814080481851037465445427938397242760489053900116601068850585081080851491721614711574314927188083391335215490591068829348069693615315039614402560000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (7577182168656273527882688742452536054552869164504584966630911564969974662150951744219468338589596054105634342539818876517032683011215508560304668672000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-35935844335663668918575826978535326684297052622207521183900936936748142138448946254047148343248003704352461915114393082702578243037051941876705166342849823153749 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 155180690814080481851037465445427938397242760489053900116601068850585081080851491721614711574314927188083391335215490591068829348069693615315039614402560000000000) * (7577182168656273527882688742452536054552869164504584966630911564969974662150951744219468338589596054105634342539818876517032683011215508560304668672000000000000000000000 : Int) = (8749525014384048414280663162988064701407578671007801144880834173122618858196569738858245071143683013621883246622757399468802517029756686331067082055465445705486262577823 : Int) * 155180690814080481851037465445427938397242760489053900116601068850585081080851491721614711574314927188083391335215490591068829348069693615315039614402560000000000 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G010082P03LogY * q11EdgeS000G010082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS000G010082P03LogY) * q11EdgeS000G010082P03LogP6) / ((1 : Rat) - (q11EdgeS000G010082P03LogY ^ 2))))) + ((q11EdgeS000G010082P03LogK : Rat) * L2.lo)) = N3.frac (8749525014384048414280663162988064701407578671007801144880834173122618858196569738858245071143683013621883246622757399468802517029756686331067082055465445705486262577823) (7577182168656273527882688742452536054552869164504584966630911564969974662150951744219468338589596054105634342539818876517032683011215508560304668672000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (1213586364978793494755771167056419744989636339852635821471725896907959340297755765474917157845629469851160576621717828391966448195751953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3358889411560183589849295788862076588684908235693807361831191966462880542875573413887764319790366389352454357905097198940883752122720641024135056588800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (775903454070402409255187327227139691986213802445269500583005344252925405404257458608073557871574635940416956676077452955344146740348468076575198072012800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-281035291637988529683160270132314289726822049745715840727725098953147216253216466907065588166044424298445692455741626733944642091922588808 : Int) * 3358889411560183589849295788862076588684908235693807361831191966462880542875573413887764319790366389352454357905097198940883752122720641024135056588800000000000 + (4319818985071891428457670061807108596030098972901808627037018790047328091970203657013472458660472914601478814074057625119477627312059833381857640687 : Int) * 1213586364978793494755771167056419744989636339852635821471725896907959340297755765474917157845629469851160576621717828391966448195751953125) * (775903454070402409255187327227139691986213802445269500583005344252925405404257458608073557871574635940416956676077452955344146740348468076575198072012800000000000 : Int) = (-179679221676322588221775921052729189852930378939671700194024049098049608011242865691745507626699794245861171089026082201410676592380061045565354188691830885771351 : Int) * 1213586364978793494755771167056419744989636339852635821471725896907959340297755765474917157845629469851160576621717828391966448195751953125 * 3358889411560183589849295788862076588684908235693807361831191966462880542875573413887764319790366389352454357905097198940883752122720641024135056588800000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G010082P03LogY * q11EdgeS000G010082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS000G010082P03LogY) * q11EdgeS000G010082P03LogP6) / ((1 : Rat) - (q11EdgeS000G010082P03LogY ^ 2))))) = N3.frac (-179679221676322588221775921052729189852930378939671700194024049098049608011242865691745507626699794245861171089026082201410676592380061045565354188691830885771351) (775903454070402409255187327227139691986213802445269500583005344252925405404257458608073557871574635940416956676077452955344146740348468076575198072012800000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (775903454070402409255187327227139691986213802445269500583005344252925405404257458608073557871574635940416956676077452955344146740348468076575198072012800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (872224797009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (775903454070402409255187327227139691986213802445269500583005344252925405404257458608073557871574635940416956676077452955344146740348468076575198072012800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-179679221676322588221775921052729189852930378939671700194024049098049608011242865691745507626699794245861171089026082201410676592380061045565354188691830885771351 : Int) * 872224797009 + (1 : Int) * 775903454070402409255187327227139691986213802445269500583005344252925405404257458608073557871574635940416956676077452955344146740348468076575198072012800000000000) * (775903454070402409255187327227139691986213802445269500583005344252925405404257458608073557871574635940416956676077452955344146740348468076575198072012800000000000 : Int) = (-179679221675433020008706193002636204735956798072842192279169612863362605162663289732078035257221784201913438030543811880047940765387653806887161916512630885771351 : Int) * 775903454070402409255187327227139691986213802445269500583005344252925405404257458608073557871574635940416956676077452955344146740348468076575198072012800000000000 * 872224797009 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G010082P03LogY * q11EdgeS000G010082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS000G010082P03LogY) * q11EdgeS000G010082P03LogP6) / ((1 : Rat) - (q11EdgeS000G010082P03LogY ^ 2))))) + ((q11EdgeS000G010082P03LogUp - q11EdgeS000G010082P03LogDown) / q11EdgeS000G010082P03LogDown)) = N3.frac (-179679221675433020008706193002636204735956798072842192279169612863362605162663289732078035257221784201913438030543811880047940765387653806887161916512630885771351) (775903454070402409255187327227139691986213802445269500583005344252925405404257458608073557871574635940416956676077452955344146740348468076575198072012800000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G010082P03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (775903454070402409255187327227139691986213802445269500583005344252925405404257458608073557871574635940416956676077452955344146740348468076575198072012800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (7577182168656273527882688742452536054552869164504584966630911564969974662150951744219468338589596054105634342539818876517032683011215508560304668672000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-179679221675433020008706193002636204735956798072842192279169612863362605162663289732078035257221784201913438030543811880047940765387653806887161916512630885771351 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 775903454070402409255187327227139691986213802445269500583005344252925405404257458608073557871574635940416956676077452955344146740348468076575198072012800000000000) * (7577182168656273527882688742452536054552869164504584966630911564969974662150951744219468338589596054105634342539818876517032683011215508560304668672000000000000000000000 : Int) = (8749525014412225412188131412970303309845457964881333303321337097197507964942150327009256372606834861640096319481852153427257442451141069225667201280878679749925172696417 : Int) * 775903454070402409255187327227139691986213802445269500583005344252925405404257458608073557871574635940416956676077452955344146740348468076575198072012800000000000 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G010082P03LogY * q11EdgeS000G010082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS000G010082P03LogY) * q11EdgeS000G010082P03LogP6) / ((1 : Rat) - (q11EdgeS000G010082P03LogY ^ 2))))) + ((q11EdgeS000G010082P03LogUp - q11EdgeS000G010082P03LogDown) / q11EdgeS000G010082P03LogDown)) + ((q11EdgeS000G010082P03LogK : Rat) * L2.hi)) = N3.frac (8749525014412225412188131412970303309845457964881333303321337097197507964942150327009256372606834861640096319481852153427257442451141069225667201280878679749925172696417) (7577182168656273527882688742452536054552869164504584966630911564969974662150951744219468338589596054105634342539818876517032683011215508560304668672000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (7577182168656273527882688742452536054552869164504584966630911564969974662150951744219468338589596054105634342539818876517032683011215508560304668672000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1269628243943 : Int) * 7577182168656273527882688742452536054552869164504584966630911564969974662150951744219468338589596054105634342539818876517032683011215508560304668672000000000000000000000 ≤ (8749525014384048414280663162988064701407578671007801144880834173122618858196569738858245071143683013621883246622757399468802517029756686331067082055465445705486262577823 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4957870818548003468499469935801295600376416446800887980618765791827343152035789975323256743299484127908060149888367768206419309744116026759566271264549260548720608411648 rfl
  have hInt115 : (8749525014384048414280663162988064701407578671007801144880834173122618858196569738858245071143683013621883246622757399468802517029756686331067082055465445705486262577823 : Int) * 1099511627776 < ((1269628243943 : Int)+1) * 7577182168656273527882688742452536054552869164504584966630911564969974662150951744219468338589596054105634342539818876517032683011215508560304668672000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2619311350108270059383218806651240454176452717703696986012145773142631510115161768896211595290111926197574192651451108310613373267099481800738397407450739451279391588351 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G010082P03LogY * q11EdgeS000G010082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS000G010082P03LogY) * q11EdgeS000G010082P03LogP6) / ((1 : Rat) - (q11EdgeS000G010082P03LogY ^ 2))))) + ((q11EdgeS000G010082P03LogK : Rat) * L2.lo))) = N3.frac (1269628243943) 1099511627776 := root129_rdn_cert (1269628243943 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (7577182168656273527882688742452536054552869164504584966630911564969974662150951744219468338589596054105634342539818876517032683011215508560304668672000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1269628243948 : Int)-1) * 7577182168656273527882688742452536054552869164504584966630911564969974662150951744219468338589596054105634342539818876517032683011215508560304668672000000000000000000000 < (8749525014412225412188131412970303309845457964881333303321337097197507964942150327009256372606834861640096319481852153427257442451141069225667201280878679749925172696417 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5630078979004270721977970417956902366457747598382655811764180216471378875537877170767722286909115345591681990412086790129314133526281722656124827030035245635366752878591 rfl
  have hInt119 : (8749525014412225412188131412970303309845457964881333303321337097197507964942150327009256372606834861640096319481852153427257442451141069225667201280878679749925172696417 : Int) * 1099511627776 ≤ (1269628243948 : Int) * 7577182168656273527882688742452536054552869164504584966630911564969974662150951744219468338589596054105634342539818876517032683011215508560304668672000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1947103189652002805904718324495633688095121566121929154866731348498595786613074573451746051680480708513952352127732086387718549484933785904179841641964754364633247121408 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G010082P03LogY * q11EdgeS000G010082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS000G010082P03LogY) * q11EdgeS000G010082P03LogP6) / ((1 : Rat) - (q11EdgeS000G010082P03LogY ^ 2))))) + ((q11EdgeS000G010082P03LogUp - q11EdgeS000G010082P03LogDown) / q11EdgeS000G010082P03LogDown)) + ((q11EdgeS000G010082P03LogK : Rat) * L2.hi))) = N3.frac (1269628243948) 1099511627776 := root129_rup_cert (1269628243948 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G010082P03LogPositive.lo = N3.frac (1269628243943) (1099511627776) := rfl
  have hBridge122 : q11EdgeS000G010082P03LogPositive.hi = N3.frac (317407060987) (274877906944) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1269628243943 : Int) * 1099511627776 = (1269628243943 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G010082P03LogY * q11EdgeS000G010082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS000G010082P03LogY) * q11EdgeS000G010082P03LogP6) / ((1 : Rat) - (q11EdgeS000G010082P03LogY ^ 2))))) + ((q11EdgeS000G010082P03LogK : Rat) * L2.lo))) = q11EdgeS000G010082P03LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1269628243948 : Int) * 274877906944 = (317407060987 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G010082P03LogY * q11EdgeS000G010082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS000G010082P03LogY) * q11EdgeS000G010082P03LogP6) / ((1 : Rat) - (q11EdgeS000G010082P03LogY ^ 2))))) + ((q11EdgeS000G010082P03LogUp - q11EdgeS000G010082P03LogDown) / q11EdgeS000G010082P03LogDown)) + ((q11EdgeS000G010082P03LogK : Rat) * L2.hi))) = q11EdgeS000G010082P03LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G010082P03LogValue : QI := ⟨((1269628243943 : Rat) / 1099511627776), ((317407060987 : Rat) / 274877906944)⟩
theorem q11EdgeS000G010082P03LogValue_exact : logI q11EdgeS000G010082P03LogArgument = q11EdgeS000G010082P03LogValue := by
  refine q11LogI082_exact q11EdgeS000G010082P03LogArgument q11EdgeS000G010082P03LogK q11EdgeS000G010082P03LogPositive q11EdgeS000G010082P03LogValue q11EdgeS000G010082P03LogK_exact q11EdgeS000G010082P03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G010082P03LogArgument = N3.frac (4958667123821368090181164552723829792385601) (1562702694192120618696323320943025376562500) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1562702694192120618696323320943025376562500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1562702694192120618696323320943025376562499 rfl
  have hInt7 : (0 : Int) * 1562702694192120618696323320943025376562500 < (4958667123821368090181164552723829792385601 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4958667123821368090181164552723829792385600 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G010082P03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G010082P03LogPositive.lo = N3.frac (1269628243943) (1099511627776) := rfl
  have hBridge10 : q11EdgeS000G010082P03LogPositive.hi = N3.frac (317407060987) (274877906944) := rfl
  have hBridge11 : q11EdgeS000G010082P03LogValue.lo = N3.frac (1269628243943) (1099511627776) := rfl
  have hBridge12 : q11EdgeS000G010082P03LogValue.hi = N3.frac (317407060987) (274877906944) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1269628243943 : Int) * 1099511627776 = (1269628243943 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS000G010082P03LogPositive.lo = q11EdgeS000G010082P03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (317407060987 : Int) * 274877906944 = (317407060987 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS000G010082P03LogPositive.hi = q11EdgeS000G010082P03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G010082P03AtanMagnitude : Rat := ((2226687150623113727199 : Rat) / 23053352712500000000)
def q11EdgeS000G010082P03AtanReduced : Rat := ((23053352712500000000 : Rat) / 2226687150623113727199)
def q11EdgeS000G010082P03AtanRatio : Rat := ((23053352712500000000 : Rat) / 2226687150623113727199)
def q11EdgeS000G010082P03AtanDown : Rat := ((11383471341 : Rat) / 1099511627776)
def q11EdgeS000G010082P03AtanUp : Rat := ((5691735671 : Rat) / 549755813888)
def q11EdgeS000G010082P03AtanIndex : Nat := 0
theorem q11EdgeS000G010082P03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G010082P03AtanArgument = q11EdgeS000G010082P03AtanMagnitude := by
  have hBridge1 : q11EdgeS000G010082P03AtanArgument = N3.frac (2226687150623113727199) (23053352712500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (23053352712500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23053352712499999999 rfl
  have hInt5 : (0 : Int) * 23053352712500000000 ≤ (2226687150623113727199 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2226687150623113727199 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G010082P03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G010082P03AtanMagnitude = N3.frac (2226687150623113727199) (23053352712500000000) := rfl
  have hInt8 : (23053352712500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (23053352712500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2226687150623113727199 : Int) * 23053352712500000000 = (2226687150623113727199 : Int) * 23053352712500000000 := rfl
  have hBridge11 : q11EdgeS000G010082P03AtanArgument = q11EdgeS000G010082P03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G010082P03AtanReduced_exact : q11AtanPArg082 q11EdgeS000G010082P03AtanMagnitude = q11EdgeS000G010082P03AtanReduced := by
  have hBridge1 : q11EdgeS000G010082P03AtanMagnitude = N3.frac (2226687150623113727199) (23053352712500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (23053352712500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23053352712499999999 rfl
  have hInt5 : (1 : Int) * 23053352712500000000 < (2226687150623113727199 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2203633797910613727198 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G010082P03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (23053352712500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2226687150623113727199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2226687150623113727199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 23053352712500000000 * (2226687150623113727199 : Int) = (23053352712500000000 : Int) * 1 * (2226687150623113727199 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G010082P03AtanMagnitude) = N3.frac (23053352712500000000) (2226687150623113727199) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G010082P03AtanReduced = N3.frac (23053352712500000000) (2226687150623113727199) := rfl
  have hInt14 : (2226687150623113727199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2226687150623113727199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (23053352712500000000 : Int) * 2226687150623113727199 = (23053352712500000000 : Int) * 2226687150623113727199 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G010082P03AtanMagnitude) = q11EdgeS000G010082P03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G010082P03AtanIndex_exact : atIdx q11EdgeS000G010082P03AtanReduced = q11EdgeS000G010082P03AtanIndex := by
  have hBridge1 : q11EdgeS000G010082P03AtanReduced = N3.frac (23053352712500000000) (2226687150623113727199) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (2226687150623113727199 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2226687150623113727198 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (23053352712500000000 : Int) * 8 < (1 : Int) * 2226687150623113727199 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2042260328923113727198 rfl
  have hBridge13 : q11EdgeS000G010082P03AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G010082P03AtanIndex]
theorem q11EdgeS000G010082P03AtanRatio_exact : (q11EdgeS000G010082P03AtanReduced - (q11EdgeS000G010082P03AtanIndex : Rat) / 4) / (1 + q11EdgeS000G010082P03AtanReduced * ((q11EdgeS000G010082P03AtanIndex : Rat) / 4)) = q11EdgeS000G010082P03AtanRatio := by
  have hBridge1 : q11EdgeS000G010082P03AtanReduced = N3.frac (23053352712500000000) (2226687150623113727199) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G010082P03AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G010082P03AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G010082P03AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G010082P03AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (2226687150623113727199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2226687150623113727199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((23053352712500000000 : Int) * 1 - (0 : Int) * 2226687150623113727199) * (2226687150623113727199 : Int) = (23053352712500000000 : Int) * 2226687150623113727199 * 1 := rfl
  have hBridge16 : (q11EdgeS000G010082P03AtanReduced - ((q11EdgeS000G010082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (23053352712500000000) (2226687150623113727199) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (2226687150623113727199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (23053352712500000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 2226687150623113727199 * 1 := rfl
  have hBridge22 : (q11EdgeS000G010082P03AtanReduced * ((q11EdgeS000G010082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G010082P03AtanReduced * ((q11EdgeS000G010082P03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2226687150623113727199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2226687150623113727199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (23053352712500000000 : Int) * 1 * (2226687150623113727199 : Int) = (23053352712500000000 : Int) * 2226687150623113727199 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G010082P03AtanReduced - ((q11EdgeS000G010082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G010082P03AtanReduced * ((q11EdgeS000G010082P03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (23053352712500000000) (2226687150623113727199) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G010082P03AtanRatio = N3.frac (23053352712500000000) (2226687150623113727199) := rfl
  have hInt35 : (2226687150623113727199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (2226687150623113727199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (23053352712500000000 : Int) * 2226687150623113727199 = (23053352712500000000 : Int) * 2226687150623113727199 := rfl
  have hBridge38 : ((q11EdgeS000G010082P03AtanReduced - ((q11EdgeS000G010082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G010082P03AtanReduced * ((q11EdgeS000G010082P03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G010082P03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G010082P03AtanDown_exact : rdn q11EdgeS000G010082P03AtanRatio = q11EdgeS000G010082P03AtanDown := by
  have hBridge1 : q11EdgeS000G010082P03AtanRatio = N3.frac (23053352712500000000) (2226687150623113727199) := rfl
  have hInt2 : 0 < (2226687150623113727199 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (11383471341 : Int) * 2226687150623113727199 ≤ (23053352712500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2123974536646491296141 rfl
  have hInt4 : (23053352712500000000 : Int) * 1099511627776 < ((11383471341 : Int)+1) * 2226687150623113727199 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 102712613976622431057 rfl
  have hBridge5 : (rdn q11EdgeS000G010082P03AtanRatio) = N3.frac (11383471341) 1099511627776 := root129_rdn_cert (11383471341 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G010082P03AtanDown = N3.frac (11383471341) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (11383471341 : Int) * 1099511627776 = (11383471341 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G010082P03AtanRatio) = q11EdgeS000G010082P03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G010082P03AtanUp_exact : rup q11EdgeS000G010082P03AtanRatio = q11EdgeS000G010082P03AtanUp := by
  have hBridge1 : q11EdgeS000G010082P03AtanRatio = N3.frac (23053352712500000000) (2226687150623113727199) := rfl
  have hInt2 : 0 < (2226687150623113727199 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((11383471342 : Int)-1) * 2226687150623113727199 < (23053352712500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2123974536646491296140 rfl
  have hInt4 : (23053352712500000000 : Int) * 1099511627776 ≤ (11383471342 : Int) * 2226687150623113727199 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 102712613976622431058 rfl
  have hBridge5 : (rup q11EdgeS000G010082P03AtanRatio) = N3.frac (11383471342) 1099511627776 := root129_rup_cert (11383471342 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G010082P03AtanUp = N3.frac (5691735671) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (11383471342 : Int) * 549755813888 = (5691735671 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G010082P03AtanRatio) = q11EdgeS000G010082P03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G010082P03AtanH0 : Rat := ((90375516741484951592198752812042917589422985035701075148932735289623556562403616056977659065828925422045285913769305814767 : Rat) / (35 * 2 ^ 400))
def q11EdgeS000G010082P03AtanH1 : Rat := ((74754738589538980992710145186655152869771896661419499186032104366298655281876047092408688690393659 : Rat) / (105 * 2 ^ 320))
def q11EdgeS000G010082P03AtanH2 : Rat := ((12366982600485829804491024067511467355641456628666303783011852321307998207 : Rat) / (35 * 2 ^ 240))
def q11EdgeS000G010082P03AtanH3 : Rat := ((1461379803884001605886564463768287607731665493445 : Rat) / (7 * 2 ^ 160))
def q11EdgeS000G010082P03AtanH4 : Rat := ((1208819796816634418793037 : Rat) / (9 * 2 ^ 80))
def q11EdgeS000G010082P03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G010082P03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G010082P03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G010082P03AtanP1 : Rat := ((129583419771368338281 : Rat) / (1 * 2 ^ 80))
def q11EdgeS000G010082P03AtanP2 : Rat := ((16791862679642654760610238780391250034961 : Rat) / (1 * 2 ^ 160))
def q11EdgeS000G010082P03AtanP3 : Rat := ((2175946990359308113955195717148782078759138538159249724642041 : Rat) / (1 * 2 ^ 240))
def q11EdgeS000G010082P03AtanP4 : Rat := ((281966652251975798021758500824795620274720576604767106416892192565016983722271521 : Rat) / (1 * 2 ^ 320))
def q11EdgeS000G010082P03AtanP5 : Rat := ((36538203060295221411176060748264078314132377118855017235455097446788103150999103923901708164460395401 : Rat) / (1 * 2 ^ 400))
def q11EdgeS000G010082P03AtanP6 : Rat := ((4734745304853730918215872551935607404145000990194942155105820626405586009151002100701697982591079630950681880505584645681 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS000G010082P03AtanH6_exact : hsum (-q11EdgeS000G010082P03AtanDown ^ 2) 6 0 = q11EdgeS000G010082P03AtanH6 := by
  have hBridge1 : q11EdgeS000G010082P03AtanDown = N3.frac (11383471341) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11383471341 : Int) * (11383471341 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (129583419771368338281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G010082P03AtanDown * q11EdgeS000G010082P03AtanDown) = N3.frac (129583419771368338281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G010082P03AtanDown ^ 2) = (q11EdgeS000G010082P03AtanDown * q11EdgeS000G010082P03AtanDown) := pow_two q11EdgeS000G010082P03AtanDown
  have hBridge8 : (q11EdgeS000G010082P03AtanDown ^ 2) = N3.frac (129583419771368338281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G010082P03AtanDown ^ 2)) = N3.frac (-129583419771368338281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (129583419771368338281) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G010082P03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G010082P03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G010082P03AtanH5_exact : hsum (-q11EdgeS000G010082P03AtanDown ^ 2) 5 1 = q11EdgeS000G010082P03AtanH5 := by
  have hBridge1 : q11EdgeS000G010082P03AtanDown = N3.frac (11383471341) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11383471341 : Int) * (11383471341 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (129583419771368338281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G010082P03AtanDown * q11EdgeS000G010082P03AtanDown) = N3.frac (129583419771368338281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G010082P03AtanDown ^ 2) = (q11EdgeS000G010082P03AtanDown * q11EdgeS000G010082P03AtanDown) := pow_two q11EdgeS000G010082P03AtanDown
  have hBridge8 : (q11EdgeS000G010082P03AtanDown ^ 2) = N3.frac (129583419771368338281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G010082P03AtanDown ^ 2)) = N3.frac (-129583419771368338281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (129583419771368338281) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G010082P03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G010082P03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-129583419771368338281 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G010082P03AtanDown ^ 2)) * q11EdgeS000G010082P03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G010082P03AtanDown ^ 2)) * q11EdgeS000G010082P03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G010082P03AtanDown ^ 2)) * q11EdgeS000G010082P03AtanH6)) = q11EdgeS000G010082P03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G010082P03AtanDown ^ 2) 5 0 q11EdgeS000G010082P03AtanH6 q11EdgeS000G010082P03AtanH5 q11EdgeS000G010082P03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_9ffdc8ac8370cf6a : q11EdgeS000G010082P03AtanH4 = N3.frac (1208819796816634418793037) (((9 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G010082P03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G010082P03AtanH4_exact : hsum (-q11EdgeS000G010082P03AtanDown ^ 2) 4 2 = q11EdgeS000G010082P03AtanH4 := by
  have hBridge1 : q11EdgeS000G010082P03AtanDown = N3.frac (11383471341) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11383471341 : Int) * (11383471341 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (129583419771368338281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G010082P03AtanDown * q11EdgeS000G010082P03AtanDown) = N3.frac (129583419771368338281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G010082P03AtanDown ^ 2) = (q11EdgeS000G010082P03AtanDown * q11EdgeS000G010082P03AtanDown) := pow_two q11EdgeS000G010082P03AtanDown
  have hBridge8 : (q11EdgeS000G010082P03AtanDown ^ 2) = N3.frac (129583419771368338281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G010082P03AtanDown ^ 2)) = N3.frac (-129583419771368338281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (129583419771368338281) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G010082P03AtanH4 = N3.frac (1208819796816634418793037) (((9 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_9ffdc8ac8370cf6a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G010082P03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-129583419771368338281 : Int) * (1 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (-11780310888306212571 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G010082P03AtanDown ^ 2)) * q11EdgeS000G010082P03AtanH5) = N3.frac (-11780310888306212571) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 80 : Nat) : Int) + (-11780310888306212571 : Int) * 9) * (((9 * 2 ^ 80 : Nat) : Int) : Int) = (1208819796816634418793037 : Int) * 9 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G010082P03AtanDown ^ 2)) * q11EdgeS000G010082P03AtanH5)) = N3.frac (1208819796816634418793037) (((9 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (1208819796816634418793037 : Int) * ((9 * 2 ^ 80 : Nat) : Int) = (1208819796816634418793037 : Int) * ((9 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G010082P03AtanDown ^ 2)) * q11EdgeS000G010082P03AtanH5)) = q11EdgeS000G010082P03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G010082P03AtanDown ^ 2) 4 1 q11EdgeS000G010082P03AtanH5 q11EdgeS000G010082P03AtanH4 q11EdgeS000G010082P03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_44136b4f9476415e : q11EdgeS000G010082P03AtanH3 = N3.frac (1461379803884001605886564463768287607731665493445) (((7 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G010082P03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G010082P03AtanH3_exact : hsum (-q11EdgeS000G010082P03AtanDown ^ 2) 3 3 = q11EdgeS000G010082P03AtanH3 := by
  have hBridge1 : q11EdgeS000G010082P03AtanDown = N3.frac (11383471341) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11383471341 : Int) * (11383471341 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (129583419771368338281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G010082P03AtanDown * q11EdgeS000G010082P03AtanDown) = N3.frac (129583419771368338281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G010082P03AtanDown ^ 2) = (q11EdgeS000G010082P03AtanDown * q11EdgeS000G010082P03AtanDown) := pow_two q11EdgeS000G010082P03AtanDown
  have hBridge8 : (q11EdgeS000G010082P03AtanDown ^ 2) = N3.frac (129583419771368338281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G010082P03AtanDown ^ 2)) = N3.frac (-129583419771368338281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (129583419771368338281) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G010082P03AtanH3 = N3.frac (1461379803884001605886564463768287607731665493445) (((7 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_44136b4f9476415e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G010082P03AtanH4 = N3.frac (1208819796816634418793037) (((9 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_9ffdc8ac8370cf6a
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt22 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-129583419771368338281 : Int) * (1208819796816634418793037 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (-17404778128758902445766992570773132038149933 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((9 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G010082P03AtanDown ^ 2)) * q11EdgeS000G010082P03AtanH4) = N3.frac (-17404778128758902445766992570773132038149933) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((7 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 160 : Nat) : Int) + (-17404778128758902445766992570773132038149933 : Int) * 7) * (((7 * 2 ^ 160 : Nat) : Int) : Int) = (1461379803884001605886564463768287607731665493445 : Int) * 7 * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G010082P03AtanDown ^ 2)) * q11EdgeS000G010082P03AtanH4)) = N3.frac (1461379803884001605886564463768287607731665493445) (((7 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((7 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt31 : (((7 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt32 : (1461379803884001605886564463768287607731665493445 : Int) * ((7 * 2 ^ 160 : Nat) : Int) = (1461379803884001605886564463768287607731665493445 : Int) * ((7 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G010082P03AtanDown ^ 2)) * q11EdgeS000G010082P03AtanH4)) = q11EdgeS000G010082P03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G010082P03AtanDown ^ 2) 3 2 q11EdgeS000G010082P03AtanH4 q11EdgeS000G010082P03AtanH3 q11EdgeS000G010082P03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_01b321f568ad4682 : q11EdgeS000G010082P03AtanH2 = N3.frac (12366982600485829804491024067511467355641456628666303783011852321307998207) (((35 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G010082P03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G010082P03AtanH2_exact : hsum (-q11EdgeS000G010082P03AtanDown ^ 2) 2 4 = q11EdgeS000G010082P03AtanH2 := by
  have hBridge1 : q11EdgeS000G010082P03AtanDown = N3.frac (11383471341) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11383471341 : Int) * (11383471341 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (129583419771368338281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G010082P03AtanDown * q11EdgeS000G010082P03AtanDown) = N3.frac (129583419771368338281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G010082P03AtanDown ^ 2) = (q11EdgeS000G010082P03AtanDown * q11EdgeS000G010082P03AtanDown) := pow_two q11EdgeS000G010082P03AtanDown
  have hBridge8 : (q11EdgeS000G010082P03AtanDown ^ 2) = N3.frac (129583419771368338281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G010082P03AtanDown ^ 2)) = N3.frac (-129583419771368338281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (129583419771368338281) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G010082P03AtanH2 = N3.frac (12366982600485829804491024067511467355641456628666303783011852321307998207) (((35 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_01b321f568ad4682
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G010082P03AtanH3 = N3.frac (1461379803884001605886564463768287607731665493445) (((7 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_44136b4f9476415e
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((7 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt22 : (((7 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt23 : (-129583419771368338281 : Int) * (1461379803884001605886564463768287607731665493445 : Int) * (((7 * 2 ^ 240 : Nat) : Int) : Int) = (-189370592572100518411687537792451030186129892605784767878217548068045 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((7 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G010082P03AtanDown ^ 2)) * q11EdgeS000G010082P03AtanH3) = N3.frac (-189370592572100518411687537792451030186129892605784767878217548068045) (((7 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((7 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt27 : (((35 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt28 : ((1 : Int) * ((7 * 2 ^ 240 : Nat) : Int) + (-189370592572100518411687537792451030186129892605784767878217548068045 : Int) * 5) * (((35 * 2 ^ 240 : Nat) : Int) : Int) = (12366982600485829804491024067511467355641456628666303783011852321307998207 : Int) * 5 * ((7 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G010082P03AtanDown ^ 2)) * q11EdgeS000G010082P03AtanH3)) = N3.frac (12366982600485829804491024067511467355641456628666303783011852321307998207) (((35 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((35 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt31 : (((35 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt32 : (12366982600485829804491024067511467355641456628666303783011852321307998207 : Int) * ((35 * 2 ^ 240 : Nat) : Int) = (12366982600485829804491024067511467355641456628666303783011852321307998207 : Int) * ((35 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G010082P03AtanDown ^ 2)) * q11EdgeS000G010082P03AtanH3)) = q11EdgeS000G010082P03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G010082P03AtanDown ^ 2) 2 3 q11EdgeS000G010082P03AtanH3 q11EdgeS000G010082P03AtanH2 q11EdgeS000G010082P03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_0145699c38bc87e3 : q11EdgeS000G010082P03AtanH1 = N3.frac (74754738589538980992710145186655152869771896661419499186032104366298655281876047092408688690393659) (((105 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G010082P03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G010082P03AtanH1_exact : hsum (-q11EdgeS000G010082P03AtanDown ^ 2) 1 5 = q11EdgeS000G010082P03AtanH1 := by
  have hBridge1 : q11EdgeS000G010082P03AtanDown = N3.frac (11383471341) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11383471341 : Int) * (11383471341 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (129583419771368338281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G010082P03AtanDown * q11EdgeS000G010082P03AtanDown) = N3.frac (129583419771368338281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G010082P03AtanDown ^ 2) = (q11EdgeS000G010082P03AtanDown * q11EdgeS000G010082P03AtanDown) := pow_two q11EdgeS000G010082P03AtanDown
  have hBridge8 : (q11EdgeS000G010082P03AtanDown ^ 2) = N3.frac (129583419771368338281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G010082P03AtanDown ^ 2)) = N3.frac (-129583419771368338281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (129583419771368338281) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G010082P03AtanH1 = N3.frac (74754738589538980992710145186655152869771896661419499186032104366298655281876047092408688690393659) (((105 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_0145699c38bc87e3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G010082P03AtanH2 = N3.frac (12366982600485829804491024067511467355641456628666303783011852321307998207) (((35 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_01b321f568ad4682
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((35 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt22 : (((35 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt23 : (-129583419771368338281 : Int) * (12366982600485829804491024067511467355641456628666303783011852321307998207 : Int) * (((35 * 2 ^ 320 : Nat) : Int) : Int) = (-1602555897623963705204843093057047107587207021115920704783969159678373482124052798328117462167 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((35 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G010082P03AtanDown ^ 2)) * q11EdgeS000G010082P03AtanH2) = N3.frac (-1602555897623963705204843093057047107587207021115920704783969159678373482124052798328117462167) (((35 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((35 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt27 : (((105 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 105 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 104)
  have hInt28 : ((1 : Int) * ((35 * 2 ^ 320 : Nat) : Int) + (-1602555897623963705204843093057047107587207021115920704783969159678373482124052798328117462167 : Int) * 3) * (((105 * 2 ^ 320 : Nat) : Int) : Int) = (74754738589538980992710145186655152869771896661419499186032104366298655281876047092408688690393659 : Int) * 3 * ((35 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G010082P03AtanDown ^ 2)) * q11EdgeS000G010082P03AtanH2)) = N3.frac (74754738589538980992710145186655152869771896661419499186032104366298655281876047092408688690393659) (((105 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((105 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 105 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 104)
  have hInt31 : (((105 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 105 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 104)
  have hInt32 : (74754738589538980992710145186655152869771896661419499186032104366298655281876047092408688690393659 : Int) * ((105 * 2 ^ 320 : Nat) : Int) = (74754738589538980992710145186655152869771896661419499186032104366298655281876047092408688690393659 : Int) * ((105 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G010082P03AtanDown ^ 2)) * q11EdgeS000G010082P03AtanH2)) = q11EdgeS000G010082P03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G010082P03AtanDown ^ 2) 1 4 q11EdgeS000G010082P03AtanH2 q11EdgeS000G010082P03AtanH1 q11EdgeS000G010082P03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_176638e5fc96db05 : q11EdgeS000G010082P03AtanH0 = N3.frac (90375516741484951592198752812042917589422985035701075148932735289623556562403616056977659065828925422045285913769305814767) (((35 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G010082P03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G010082P03AtanH0_exact : hsum (-q11EdgeS000G010082P03AtanDown ^ 2) 0 6 = q11EdgeS000G010082P03AtanH0 := by
  have hBridge1 : q11EdgeS000G010082P03AtanDown = N3.frac (11383471341) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11383471341 : Int) * (11383471341 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (129583419771368338281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G010082P03AtanDown * q11EdgeS000G010082P03AtanDown) = N3.frac (129583419771368338281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G010082P03AtanDown ^ 2) = (q11EdgeS000G010082P03AtanDown * q11EdgeS000G010082P03AtanDown) := pow_two q11EdgeS000G010082P03AtanDown
  have hBridge8 : (q11EdgeS000G010082P03AtanDown ^ 2) = N3.frac (129583419771368338281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G010082P03AtanDown ^ 2)) = N3.frac (-129583419771368338281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (129583419771368338281) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G010082P03AtanH0 = N3.frac (90375516741484951592198752812042917589422985035701075148932735289623556562403616056977659065828925422045285913769305814767) (((35 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_176638e5fc96db05
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G010082P03AtanH1 = N3.frac (74754738589538980992710145186655152869771896661419499186032104366298655281876047092408688690393659) (((105 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_0145699c38bc87e3
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((105 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 105 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 104)
  have hInt22 : (((35 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt23 : (-129583419771368338281 : Int) * (74754738589538980992710145186655152869771896661419499186032104366298655281876047092408688690393659 : Int) * (((35 * 2 ^ 400 : Nat) : Int) : Int) = (-3228991556849045758418208062498012116717713321747800140342189299110208185825755059928298975898678211325105276856453393 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((105 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G010082P03AtanDown ^ 2)) * q11EdgeS000G010082P03AtanH1) = N3.frac (-3228991556849045758418208062498012116717713321747800140342189299110208185825755059928298975898678211325105276856453393) (((35 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((35 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt27 : (((35 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt28 : ((1 : Int) * ((35 * 2 ^ 400 : Nat) : Int) + (-3228991556849045758418208062498012116717713321747800140342189299110208185825755059928298975898678211325105276856453393 : Int) * 1) * (((35 * 2 ^ 400 : Nat) : Int) : Int) = (90375516741484951592198752812042917589422985035701075148932735289623556562403616056977659065828925422045285913769305814767 : Int) * 1 * ((35 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G010082P03AtanDown ^ 2)) * q11EdgeS000G010082P03AtanH1)) = N3.frac (90375516741484951592198752812042917589422985035701075148932735289623556562403616056977659065828925422045285913769305814767) (((35 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((35 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt31 : (((35 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt32 : (90375516741484951592198752812042917589422985035701075148932735289623556562403616056977659065828925422045285913769305814767 : Int) * ((35 * 2 ^ 400 : Nat) : Int) = (90375516741484951592198752812042917589422985035701075148932735289623556562403616056977659065828925422045285913769305814767 : Int) * ((35 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G010082P03AtanDown ^ 2)) * q11EdgeS000G010082P03AtanH1)) = q11EdgeS000G010082P03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G010082P03AtanDown ^ 2) 0 5 q11EdgeS000G010082P03AtanH1 q11EdgeS000G010082P03AtanH0 q11EdgeS000G010082P03AtanH1_exact hBridge33
theorem q11EdgeS000G010082P03AtanP0_exact : (q11EdgeS000G010082P03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G010082P03AtanP0 := by
  have hBridge1 : q11EdgeS000G010082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G010082P03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_c46c8cdee4427e36 : q11EdgeS000G010082P03AtanP1 = N3.frac (129583419771368338281) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G010082P03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G010082P03AtanP1_exact : (q11EdgeS000G010082P03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G010082P03AtanP1 := by
  have hBridge1 : q11EdgeS000G010082P03AtanP1 = N3.frac (129583419771368338281) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_c46c8cdee4427e36
  have hBridge2 : q11EdgeS000G010082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G010082P03AtanDown = N3.frac (11383471341) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (11383471341 : Int) * (11383471341 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (129583419771368338281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G010082P03AtanDown * q11EdgeS000G010082P03AtanDown) = N3.frac (129583419771368338281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G010082P03AtanDown ^ 2) = (q11EdgeS000G010082P03AtanDown * q11EdgeS000G010082P03AtanDown) := pow_two q11EdgeS000G010082P03AtanDown
  have hBridge10 : (q11EdgeS000G010082P03AtanDown ^ 2) = N3.frac (129583419771368338281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (129583419771368338281 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (129583419771368338281 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G010082P03AtanP0 * (q11EdgeS000G010082P03AtanDown ^ 2)) = N3.frac (129583419771368338281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (129583419771368338281 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (129583419771368338281 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G010082P03AtanP0 * (q11EdgeS000G010082P03AtanDown ^ 2)) = q11EdgeS000G010082P03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G010082P03AtanDown ^ 2) 0 q11EdgeS000G010082P03AtanP0 q11EdgeS000G010082P03AtanP1 q11EdgeS000G010082P03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_21d2520973f417a8 : q11EdgeS000G010082P03AtanP2 = N3.frac (16791862679642654760610238780391250034961) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G010082P03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G010082P03AtanP2_exact : (q11EdgeS000G010082P03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G010082P03AtanP2 := by
  have hBridge1 : q11EdgeS000G010082P03AtanP2 = N3.frac (16791862679642654760610238780391250034961) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_21d2520973f417a8
  have hBridge2 : q11EdgeS000G010082P03AtanP1 = N3.frac (129583419771368338281) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_c46c8cdee4427e36
  have hBridge3 : q11EdgeS000G010082P03AtanDown = N3.frac (11383471341) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (11383471341 : Int) * (11383471341 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (129583419771368338281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G010082P03AtanDown * q11EdgeS000G010082P03AtanDown) = N3.frac (129583419771368338281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G010082P03AtanDown ^ 2) = (q11EdgeS000G010082P03AtanDown * q11EdgeS000G010082P03AtanDown) := pow_two q11EdgeS000G010082P03AtanDown
  have hBridge10 : (q11EdgeS000G010082P03AtanDown ^ 2) = N3.frac (129583419771368338281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (129583419771368338281 : Int) * (129583419771368338281 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (16791862679642654760610238780391250034961 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G010082P03AtanP1 * (q11EdgeS000G010082P03AtanDown ^ 2)) = N3.frac (16791862679642654760610238780391250034961) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (16791862679642654760610238780391250034961 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (16791862679642654760610238780391250034961 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G010082P03AtanP1 * (q11EdgeS000G010082P03AtanDown ^ 2)) = q11EdgeS000G010082P03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G010082P03AtanDown ^ 2) 1 q11EdgeS000G010082P03AtanP1 q11EdgeS000G010082P03AtanP2 q11EdgeS000G010082P03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_1599ca92d2b9c22a : q11EdgeS000G010082P03AtanP3 = N3.frac (2175946990359308113955195717148782078759138538159249724642041) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G010082P03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G010082P03AtanP3_exact : (q11EdgeS000G010082P03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G010082P03AtanP3 := by
  have hBridge1 : q11EdgeS000G010082P03AtanP3 = N3.frac (2175946990359308113955195717148782078759138538159249724642041) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_1599ca92d2b9c22a
  have hBridge2 : q11EdgeS000G010082P03AtanP2 = N3.frac (16791862679642654760610238780391250034961) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_21d2520973f417a8
  have hBridge3 : q11EdgeS000G010082P03AtanDown = N3.frac (11383471341) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (11383471341 : Int) * (11383471341 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (129583419771368338281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G010082P03AtanDown * q11EdgeS000G010082P03AtanDown) = N3.frac (129583419771368338281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G010082P03AtanDown ^ 2) = (q11EdgeS000G010082P03AtanDown * q11EdgeS000G010082P03AtanDown) := pow_two q11EdgeS000G010082P03AtanDown
  have hBridge10 : (q11EdgeS000G010082P03AtanDown ^ 2) = N3.frac (129583419771368338281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (16791862679642654760610238780391250034961 : Int) * (129583419771368338281 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (2175946990359308113955195717148782078759138538159249724642041 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G010082P03AtanP2 * (q11EdgeS000G010082P03AtanDown ^ 2)) = N3.frac (2175946990359308113955195717148782078759138538159249724642041) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2175946990359308113955195717148782078759138538159249724642041 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (2175946990359308113955195717148782078759138538159249724642041 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G010082P03AtanP2 * (q11EdgeS000G010082P03AtanDown ^ 2)) = q11EdgeS000G010082P03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G010082P03AtanDown ^ 2) 2 q11EdgeS000G010082P03AtanP2 q11EdgeS000G010082P03AtanP3 q11EdgeS000G010082P03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_b94bd2d93963ebec : q11EdgeS000G010082P03AtanP4 = N3.frac (281966652251975798021758500824795620274720576604767106416892192565016983722271521) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G010082P03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G010082P03AtanP4_exact : (q11EdgeS000G010082P03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G010082P03AtanP4 := by
  have hBridge1 : q11EdgeS000G010082P03AtanP4 = N3.frac (281966652251975798021758500824795620274720576604767106416892192565016983722271521) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_b94bd2d93963ebec
  have hBridge2 : q11EdgeS000G010082P03AtanP3 = N3.frac (2175946990359308113955195717148782078759138538159249724642041) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_1599ca92d2b9c22a
  have hBridge3 : q11EdgeS000G010082P03AtanDown = N3.frac (11383471341) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (11383471341 : Int) * (11383471341 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (129583419771368338281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G010082P03AtanDown * q11EdgeS000G010082P03AtanDown) = N3.frac (129583419771368338281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G010082P03AtanDown ^ 2) = (q11EdgeS000G010082P03AtanDown * q11EdgeS000G010082P03AtanDown) := pow_two q11EdgeS000G010082P03AtanDown
  have hBridge10 : (q11EdgeS000G010082P03AtanDown ^ 2) = N3.frac (129583419771368338281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2175946990359308113955195717148782078759138538159249724642041 : Int) * (129583419771368338281 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (281966652251975798021758500824795620274720576604767106416892192565016983722271521 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G010082P03AtanP3 * (q11EdgeS000G010082P03AtanDown ^ 2)) = N3.frac (281966652251975798021758500824795620274720576604767106416892192565016983722271521) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (281966652251975798021758500824795620274720576604767106416892192565016983722271521 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (281966652251975798021758500824795620274720576604767106416892192565016983722271521 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G010082P03AtanP3 * (q11EdgeS000G010082P03AtanDown ^ 2)) = q11EdgeS000G010082P03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G010082P03AtanDown ^ 2) 3 q11EdgeS000G010082P03AtanP3 q11EdgeS000G010082P03AtanP4 q11EdgeS000G010082P03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_11b160e520d80d21 : q11EdgeS000G010082P03AtanP5 = N3.frac (36538203060295221411176060748264078314132377118855017235455097446788103150999103923901708164460395401) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G010082P03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G010082P03AtanP5_exact : (q11EdgeS000G010082P03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G010082P03AtanP5 := by
  have hBridge1 : q11EdgeS000G010082P03AtanP5 = N3.frac (36538203060295221411176060748264078314132377118855017235455097446788103150999103923901708164460395401) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_11b160e520d80d21
  have hBridge2 : q11EdgeS000G010082P03AtanP4 = N3.frac (281966652251975798021758500824795620274720576604767106416892192565016983722271521) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_b94bd2d93963ebec
  have hBridge3 : q11EdgeS000G010082P03AtanDown = N3.frac (11383471341) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (11383471341 : Int) * (11383471341 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (129583419771368338281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G010082P03AtanDown * q11EdgeS000G010082P03AtanDown) = N3.frac (129583419771368338281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G010082P03AtanDown ^ 2) = (q11EdgeS000G010082P03AtanDown * q11EdgeS000G010082P03AtanDown) := pow_two q11EdgeS000G010082P03AtanDown
  have hBridge10 : (q11EdgeS000G010082P03AtanDown ^ 2) = N3.frac (129583419771368338281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (281966652251975798021758500824795620274720576604767106416892192565016983722271521 : Int) * (129583419771368338281 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (36538203060295221411176060748264078314132377118855017235455097446788103150999103923901708164460395401 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G010082P03AtanP4 * (q11EdgeS000G010082P03AtanDown ^ 2)) = N3.frac (36538203060295221411176060748264078314132377118855017235455097446788103150999103923901708164460395401) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (36538203060295221411176060748264078314132377118855017235455097446788103150999103923901708164460395401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (36538203060295221411176060748264078314132377118855017235455097446788103150999103923901708164460395401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G010082P03AtanP4 * (q11EdgeS000G010082P03AtanDown ^ 2)) = q11EdgeS000G010082P03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G010082P03AtanDown ^ 2) 4 q11EdgeS000G010082P03AtanP4 q11EdgeS000G010082P03AtanP5 q11EdgeS000G010082P03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_3f24858a5a3a0965 : q11EdgeS000G010082P03AtanP6 = N3.frac (4734745304853730918215872551935607404145000990194942155105820626405586009151002100701697982591079630950681880505584645681) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS000G010082P03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G010082P03AtanP6_exact : (q11EdgeS000G010082P03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G010082P03AtanP6 := by
  have hBridge1 : q11EdgeS000G010082P03AtanP6 = N3.frac (4734745304853730918215872551935607404145000990194942155105820626405586009151002100701697982591079630950681880505584645681) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_3f24858a5a3a0965
  have hBridge2 : q11EdgeS000G010082P03AtanP5 = N3.frac (36538203060295221411176060748264078314132377118855017235455097446788103150999103923901708164460395401) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_11b160e520d80d21
  have hBridge3 : q11EdgeS000G010082P03AtanDown = N3.frac (11383471341) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (11383471341 : Int) * (11383471341 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (129583419771368338281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G010082P03AtanDown * q11EdgeS000G010082P03AtanDown) = N3.frac (129583419771368338281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G010082P03AtanDown ^ 2) = (q11EdgeS000G010082P03AtanDown * q11EdgeS000G010082P03AtanDown) := pow_two q11EdgeS000G010082P03AtanDown
  have hBridge10 : (q11EdgeS000G010082P03AtanDown ^ 2) = N3.frac (129583419771368338281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (36538203060295221411176060748264078314132377118855017235455097446788103150999103923901708164460395401 : Int) * (129583419771368338281 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (4734745304853730918215872551935607404145000990194942155105820626405586009151002100701697982591079630950681880505584645681 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G010082P03AtanP5 * (q11EdgeS000G010082P03AtanDown ^ 2)) = N3.frac (4734745304853730918215872551935607404145000990194942155105820626405586009151002100701697982591079630950681880505584645681) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4734745304853730918215872551935607404145000990194942155105820626405586009151002100701697982591079630950681880505584645681 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (4734745304853730918215872551935607404145000990194942155105820626405586009151002100701697982591079630950681880505584645681 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G010082P03AtanP5 * (q11EdgeS000G010082P03AtanDown ^ 2)) = q11EdgeS000G010082P03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G010082P03AtanDown ^ 2) 5 q11EdgeS000G010082P03AtanP5 q11EdgeS000G010082P03AtanP6 q11EdgeS000G010082P03AtanP5_exact hBridge19
def q11EdgeS000G010082P03AtanSeries : QI := ⟨((16168454819719919286273405500877814178034743687082315150446188236387460207420778376909748055966871403248278301608156420580167096147356164952272179316431625801 : Rat) / (455 * 2 ^ 520)), ((16168454821140314876667185739005064849163421666717930544085217485870013245102544324064756021347543103811897982286125914655440191880848973918006668281998631351 : Rat) / (455 * 2 ^ 520))⟩
def q11EdgeS000G010082P03AtanShifted : QI := ⟨((16168454819719919286273405500877814178034743687082315150446188236387460207420778376909748055966871403248278301608156420580167096147356164952272179316431625801 : Rat) / (455 * 2 ^ 520)), ((16168454821140314876667185739005064849163421666717930544085217485870013245102544324064756021347543103811897982286125914655440191880848973918006668281998631351 : Rat) / (455 * 2 ^ 520))⟩
def q11EdgeS000G010082P03AtanPositive : QI := ⟨((46482263679760451098286658418282475924957196530045357733018076709521810115351556587753836324680244374024277214036598898703087030141586991188378726670730200141028092496187493 : Rat) / (8678436279296875 * 2 ^ 520)), ((46482263679787542994309502495898706302572564231358199151823828737098172018367989695739877648084470781263295297073600967229582918850489393779759051040451511479201061497597851 : Rat) / (8678436279296875 * 2 ^ 520))⟩
def q11EdgeS000G010082P03AtanValue : QI := ⟨((1715725761537 : Rat) / 1099511627776), ((1715725761539 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_0b4dffabc5184f85 : q11EdgeS000G010082P03AtanSeries.lo = N3.frac (16168454819719919286273405500877814178034743687082315150446188236387460207420778376909748055966871403248278301608156420580167096147356164952272179316431625801) (((455 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G010082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a616326e694d0ec1 : q11EdgeS000G010082P03AtanSeries.hi = N3.frac (16168454821140314876667185739005064849163421666717930544085217485870013245102544324064756021347543103811897982286125914655440191880848973918006668281998631351) (((455 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G010082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G010082P03AtanSeries_exact : atser q11EdgeS000G010082P03AtanRatio = q11EdgeS000G010082P03AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G010082P03AtanRatio q11EdgeS000G010082P03AtanDown q11EdgeS000G010082P03AtanUp q11EdgeS000G010082P03AtanH0 q11EdgeS000G010082P03AtanP6 q11EdgeS000G010082P03AtanSeries
    q11EdgeS000G010082P03AtanDown_exact q11EdgeS000G010082P03AtanUp_exact q11EdgeS000G010082P03AtanH0_exact q11EdgeS000G010082P03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G010082P03AtanDown = N3.frac (11383471341) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G010082P03AtanUp = N3.frac (5691735671) (549755813888) := rfl
  have hBridge6 : q11EdgeS000G010082P03AtanH0 = N3.frac (90375516741484951592198752812042917589422985035701075148932735289623556562403616056977659065828925422045285913769305814767) (((35 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_176638e5fc96db05
  have hBridge7 : q11EdgeS000G010082P03AtanP6 = N3.frac (4734745304853730918215872551935607404145000990194942155105820626405586009151002100701697982591079630950681880505584645681) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_3f24858a5a3a0965
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (11383471341 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11383471341 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G010082P03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((35 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt14 : (((35 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt15 : (11383471341 : Int) * (90375516741484951592198752812042917589422985035701075148932735289623556562403616056977659065828925422045285913769305814767 : Int) * (((35 * 2 ^ 440 : Nat) : Int) : Int) = (1028787104754759652232566821811833712041221354880575050800763098906169090806614041459372605053132404950678841803543890027864799092547 : Int) * 1099511627776 * ((35 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G010082P03AtanDown * q11EdgeS000G010082P03AtanH0) = N3.frac (1028787104754759652232566821811833712041221354880575050800763098906169090806614041459372605053132404950678841803543890027864799092547) (((35 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (11383471341 : Int) * (4734745304853730918215872551935607404145000990194942155105820626405586009151002100701697982591079630950681880505584645681 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (53897837484736754104436000046267520962512023380300746025799885922974656177480996154768574974863071901175943771143309404559302928221 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G010082P03AtanDown * q11EdgeS000G010082P03AtanP6) = N3.frac (53897837484736754104436000046267520962512023380300746025799885922974656177480996154768574974863071901175943771143309404559302928221) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (53897837484736754104436000046267520962512023380300746025799885922974656177480996154768574974863071901175943771143309404559302928221 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (53897837484736754104436000046267520962512023380300746025799885922974656177480996154768574974863071901175943771143309404559302928221 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G010082P03AtanDown * q11EdgeS000G010082P03AtanP6) / (13 : Rat)) = N3.frac (53897837484736754104436000046267520962512023380300746025799885922974656177480996154768574974863071901175943771143309404559302928221) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((35 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt32 : ((1028787104754759652232566821811833712041221354880575050800763098906169090806614041459372605053132404950678841803543890027864799092547 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (53897837484736754104436000046267520962512023380300746025799885922974656177480996154768574974863071901175943771143309404559302928221 : Int) * ((35 * 2 ^ 440 : Nat) : Int)) * (((455 * 2 ^ 520 : Nat) : Int) : Int) = (16168454819719919286273405500877814178034743687082315150446188236387460207420778376909748055966871403248278301608156420580167096147356164952272179316431625801 : Int) * ((35 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G010082P03AtanDown * q11EdgeS000G010082P03AtanH0) - ((q11EdgeS000G010082P03AtanDown * q11EdgeS000G010082P03AtanP6) / (13 : Rat))) = N3.frac (16168454819719919286273405500877814178034743687082315150446188236387460207420778376909748055966871403248278301608156420580167096147356164952272179316431625801) (((455 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((35 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt37 : ((1028787104754759652232566821811833712041221354880575050800763098906169090806614041459372605053132404950678841803543890027864799092547 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (53897837484736754104436000046267520962512023380300746025799885922974656177480996154768574974863071901175943771143309404559302928221 : Int) * ((35 * 2 ^ 440 : Nat) : Int)) * (((455 * 2 ^ 520 : Nat) : Int) : Int) = (16168454819719919286273409273726438109607530997602318389172655612229096828473000182901762664192803826918009135408404660995200178463420144983930498467636601271 : Int) * ((35 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G010082P03AtanDown * q11EdgeS000G010082P03AtanH0) + ((q11EdgeS000G010082P03AtanDown * q11EdgeS000G010082P03AtanP6) / (13 : Rat))) = N3.frac (16168454819719919286273409273726438109607530997602318389172655612229096828473000182901762664192803826918009135408404660995200178463420144983930498467636601271) (((455 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((5691735671 : Int) * 1099511627776 - (11383471341 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS000G010082P03AtanUp - q11EdgeS000G010082P03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt47 : ((16168454819719919286273409273726438109607530997602318389172655612229096828473000182901762664192803826918009135408404660995200178463420144983930498467636601271 : Int) * 1099511627776 + (1 : Int) * ((455 * 2 ^ 520 : Nat) : Int)) * (((455 * 2 ^ 520 : Nat) : Int) : Int) = (16168454821140314876667185739005064849163421666717930544085217485870013245102544324064756021347543103811897982286125914655440191880848973918006668281998631351 : Int) * ((455 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G010082P03AtanDown * q11EdgeS000G010082P03AtanH0) + ((q11EdgeS000G010082P03AtanDown * q11EdgeS000G010082P03AtanP6) / (13 : Rat))) + (q11EdgeS000G010082P03AtanUp - q11EdgeS000G010082P03AtanDown)) = N3.frac (16168454821140314876667185739005064849163421666717930544085217485870013245102544324064756021347543103811897982286125914655440191880848973918006668281998631351) (((455 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G010082P03AtanSeries.lo = N3.frac (16168454819719919286273405500877814178034743687082315150446188236387460207420778376909748055966871403248278301608156420580167096147356164952272179316431625801) (((455 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0b4dffabc5184f85
  have hBridge52 : q11EdgeS000G010082P03AtanSeries.hi = N3.frac (16168454821140314876667185739005064849163421666717930544085217485870013245102544324064756021347543103811897982286125914655440191880848973918006668281998631351) (((455 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a616326e694d0ec1
  have hInt53 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt54 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt55 : (16168454819719919286273405500877814178034743687082315150446188236387460207420778376909748055966871403248278301608156420580167096147356164952272179316431625801 : Int) * ((455 * 2 ^ 520 : Nat) : Int) = (16168454819719919286273405500877814178034743687082315150446188236387460207420778376909748055966871403248278301608156420580167096147356164952272179316431625801 : Int) * ((455 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G010082P03AtanDown * q11EdgeS000G010082P03AtanH0) - ((q11EdgeS000G010082P03AtanDown * q11EdgeS000G010082P03AtanP6) / (13 : Rat))) = q11EdgeS000G010082P03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt58 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt59 : (16168454821140314876667185739005064849163421666717930544085217485870013245102544324064756021347543103811897982286125914655440191880848973918006668281998631351 : Int) * ((455 * 2 ^ 520 : Nat) : Int) = (16168454821140314876667185739005064849163421666717930544085217485870013245102544324064756021347543103811897982286125914655440191880848973918006668281998631351 : Int) * ((455 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G010082P03AtanDown * q11EdgeS000G010082P03AtanH0) + ((q11EdgeS000G010082P03AtanDown * q11EdgeS000G010082P03AtanP6) / (13 : Rat))) + (q11EdgeS000G010082P03AtanUp - q11EdgeS000G010082P03AtanDown)) = q11EdgeS000G010082P03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_8d6ee6d624d34f0c : q11EdgeS000G010082P03AtanShifted.lo = N3.frac (16168454819719919286273405500877814178034743687082315150446188236387460207420778376909748055966871403248278301608156420580167096147356164952272179316431625801) (((455 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G010082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8827d3ad7fd75b74 : q11EdgeS000G010082P03AtanShifted.hi = N3.frac (16168454821140314876667185739005064849163421666717930544085217485870013245102544324064756021347543103811897982286125914655440191880848973918006668281998631351) (((455 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G010082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G010082P03AtanShifted_exact : atanS q11EdgeS000G010082P03AtanReduced = q11EdgeS000G010082P03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G010082P03AtanReduced q11EdgeS000G010082P03AtanRatio q11EdgeS000G010082P03AtanIndex q11EdgeS000G010082P03AtanSeries q11EdgeS000G010082P03AtanShifted
    q11EdgeS000G010082P03AtanIndex_exact q11EdgeS000G010082P03AtanRatio_exact q11EdgeS000G010082P03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G010082P03AtanSeries.lo = N3.frac (16168454819719919286273405500877814178034743687082315150446188236387460207420778376909748055966871403248278301608156420580167096147356164952272179316431625801) (((455 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0b4dffabc5184f85
  have hBridge5 : q11EdgeS000G010082P03AtanSeries.hi = N3.frac (16168454821140314876667185739005064849163421666717930544085217485870013245102544324064756021347543103811897982286125914655440191880848973918006668281998631351) (((455 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a616326e694d0ec1
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt8 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt9 : ((0 : Int) * ((455 * 2 ^ 520 : Nat) : Int) + (16168454819719919286273405500877814178034743687082315150446188236387460207420778376909748055966871403248278301608156420580167096147356164952272179316431625801 : Int) * 1) * (((455 * 2 ^ 520 : Nat) : Int) : Int) = (16168454819719919286273405500877814178034743687082315150446188236387460207420778376909748055966871403248278301608156420580167096147356164952272179316431625801 : Int) * 1 * ((455 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G010082P03AtanSeries.lo) = N3.frac (16168454819719919286273405500877814178034743687082315150446188236387460207420778376909748055966871403248278301608156420580167096147356164952272179316431625801) (((455 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt13 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt14 : ((0 : Int) * ((455 * 2 ^ 520 : Nat) : Int) + (16168454821140314876667185739005064849163421666717930544085217485870013245102544324064756021347543103811897982286125914655440191880848973918006668281998631351 : Int) * 1) * (((455 * 2 ^ 520 : Nat) : Int) : Int) = (16168454821140314876667185739005064849163421666717930544085217485870013245102544324064756021347543103811897982286125914655440191880848973918006668281998631351 : Int) * 1 * ((455 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G010082P03AtanSeries.hi) = N3.frac (16168454821140314876667185739005064849163421666717930544085217485870013245102544324064756021347543103811897982286125914655440191880848973918006668281998631351) (((455 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G010082P03AtanShifted.lo = N3.frac (16168454819719919286273405500877814178034743687082315150446188236387460207420778376909748055966871403248278301608156420580167096147356164952272179316431625801) (((455 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8d6ee6d624d34f0c
  have hBridge17 : q11EdgeS000G010082P03AtanShifted.hi = N3.frac (16168454821140314876667185739005064849163421666717930544085217485870013245102544324064756021347543103811897982286125914655440191880848973918006668281998631351) (((455 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8827d3ad7fd75b74
  have hInt18 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt19 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt20 : (16168454819719919286273405500877814178034743687082315150446188236387460207420778376909748055966871403248278301608156420580167096147356164952272179316431625801 : Int) * ((455 * 2 ^ 520 : Nat) : Int) = (16168454819719919286273405500877814178034743687082315150446188236387460207420778376909748055966871403248278301608156420580167096147356164952272179316431625801 : Int) * ((455 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G010082P03AtanSeries.lo) = q11EdgeS000G010082P03AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt23 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt24 : (16168454821140314876667185739005064849163421666717930544085217485870013245102544324064756021347543103811897982286125914655440191880848973918006668281998631351 : Int) * ((455 * 2 ^ 520 : Nat) : Int) = (16168454821140314876667185739005064849163421666717930544085217485870013245102544324064756021347543103811897982286125914655440191880848973918006668281998631351 : Int) * ((455 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G010082P03AtanSeries.hi) = q11EdgeS000G010082P03AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G010082P03AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_d2afb0ed4a68176e : q11EdgeS000G010082P03AtanPositive.lo = N3.frac (46482263679760451098286658418282475924957196530045357733018076709521810115351556587753836324680244374024277214036598898703087030141586991188378726670730200141028092496187493) (((8678436279296875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G010082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_fa891dbf594faa72 : q11EdgeS000G010082P03AtanPositive.hi = N3.frac (46482263679787542994309502495898706302572564231358199151823828737098172018367989695739877648084470781263295297073600967229582918850489393779759051040451511479201061497597851) (((8678436279296875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G010082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G010082P03AtanPositive_exact : atanP q11EdgeS000G010082P03AtanMagnitude = q11EdgeS000G010082P03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G010082P03AtanMagnitude q11EdgeS000G010082P03AtanReduced q11EdgeS000G010082P03AtanShifted q11EdgeS000G010082P03AtanPositive
    q11EdgeS000G010082P03AtanReduced_exact q11EdgeS000G010082P03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G010082P03AtanMagnitude = N3.frac (2226687150623113727199) (23053352712500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (23053352712500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23053352712499999999 rfl
  have hInt7 : (1 : Int) * 23053352712500000000 < (2226687150623113727199 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2203633797910613727198 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G010082P03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G010082P03AtanShifted.lo = N3.frac (16168454819719919286273405500877814178034743687082315150446188236387460207420778376909748055966871403248278301608156420580167096147356164952272179316431625801) (((455 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8d6ee6d624d34f0c
  have hBridge24 : q11EdgeS000G010082P03AtanShifted.hi = N3.frac (16168454821140314876667185739005064849163421666717930544085217485870013245102544324064756021347543103811897982286125914655440191880848973918006668281998631351) (((455 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8827d3ad7fd75b74
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt32 : (((8678436279296875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt33 : ((157079632679489661923 : Int) * ((455 * 2 ^ 520 : Nat) : Int) - (16168454821140314876667185739005064849163421666717930544085217485870013245102544324064756021347543103811897982286125914655440191880848973918006668281998631351 : Int) * 100000000000000000000) * (((8678436279296875 * 2 ^ 520 : Nat) : Int) : Int) = (46482263679760451098286658418282475924957196530045357733018076709521810115351556587753836324680244374024277214036598898703087030141586991188378726670730200141028092496187493 : Int) * 100000000000000000000 * ((455 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G010082P03AtanShifted.hi) = N3.frac (46482263679760451098286658418282475924957196530045357733018076709521810115351556587753836324680244374024277214036598898703087030141586991188378726670730200141028092496187493) (((8678436279296875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt42 : (((8678436279296875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt43 : ((314159265358979323847 : Int) * ((455 * 2 ^ 520 : Nat) : Int) - (16168454819719919286273405500877814178034743687082315150446188236387460207420778376909748055966871403248278301608156420580167096147356164952272179316431625801 : Int) * 200000000000000000000) * (((8678436279296875 * 2 ^ 520 : Nat) : Int) : Int) = (46482263679787542994309502495898706302572564231358199151823828737098172018367989695739877648084470781263295297073600967229582918850489393779759051040451511479201061497597851 : Int) * 200000000000000000000 * ((455 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G010082P03AtanShifted.lo) = N3.frac (46482263679787542994309502495898706302572564231358199151823828737098172018367989695739877648084470781263295297073600967229582918850489393779759051040451511479201061497597851) (((8678436279296875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G010082P03AtanPositive.lo = N3.frac (46482263679760451098286658418282475924957196530045357733018076709521810115351556587753836324680244374024277214036598898703087030141586991188378726670730200141028092496187493) (((8678436279296875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d2afb0ed4a68176e
  have hBridge46 : q11EdgeS000G010082P03AtanPositive.hi = N3.frac (46482263679787542994309502495898706302572564231358199151823828737098172018367989695739877648084470781263295297073600967229582918850489393779759051040451511479201061497597851) (((8678436279296875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fa891dbf594faa72
  have hInt47 : (((8678436279296875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt48 : (((8678436279296875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt49 : (46482263679760451098286658418282475924957196530045357733018076709521810115351556587753836324680244374024277214036598898703087030141586991188378726670730200141028092496187493 : Int) * ((8678436279296875 * 2 ^ 520 : Nat) : Int) = (46482263679760451098286658418282475924957196530045357733018076709521810115351556587753836324680244374024277214036598898703087030141586991188378726670730200141028092496187493 : Int) * ((8678436279296875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G010082P03AtanShifted.hi) = q11EdgeS000G010082P03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((8678436279296875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt52 : (((8678436279296875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt53 : (46482263679787542994309502495898706302572564231358199151823828737098172018367989695739877648084470781263295297073600967229582918850489393779759051040451511479201061497597851 : Int) * ((8678436279296875 * 2 ^ 520 : Nat) : Int) = (46482263679787542994309502495898706302572564231358199151823828737098172018367989695739877648084470781263295297073600967229582918850489393779759051040451511479201061497597851 : Int) * ((8678436279296875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G010082P03AtanShifted.lo) = q11EdgeS000G010082P03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G010082P03AtanValue_exact : atanI q11EdgeS000G010082P03AtanArgument = q11EdgeS000G010082P03AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G010082P03AtanArgument q11EdgeS000G010082P03AtanMagnitude q11EdgeS000G010082P03AtanPositive q11EdgeS000G010082P03AtanValue
    q11EdgeS000G010082P03AtanMagnitude_exact q11EdgeS000G010082P03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G010082P03AtanArgument = N3.frac (2226687150623113727199) (23053352712500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (23053352712500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23053352712499999999 rfl
  have hInt7 : (0 : Int) * 23053352712500000000 ≤ (2226687150623113727199 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2226687150623113727199 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G010082P03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G010082P03AtanPositive.lo = N3.frac (46482263679760451098286658418282475924957196530045357733018076709521810115351556587753836324680244374024277214036598898703087030141586991188378726670730200141028092496187493) (((8678436279296875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d2afb0ed4a68176e
  have hBridge10 : q11EdgeS000G010082P03AtanPositive.hi = N3.frac (46482263679787542994309502495898706302572564231358199151823828737098172018367989695739877648084470781263295297073600967229582918850489393779759051040451511479201061497597851) (((8678436279296875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fa891dbf594faa72
  have hInt11 : 0 < ((8678436279296875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 8678436279296875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt12 : (1715725761537 : Int) * ((8678436279296875 * 2 ^ 520 : Nat) : Int) ≤ (46482263679760451098286658418282475924957196530045357733018076709521810115351556587753836324680244374024277214036598898703087030141586991188378726670730200141028092496187493 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 26547657298813235051288735655127199800952675896713635616779891181308524232516525137717026852908670257335173885612185762582749392285877792650370412842763542627401502522605568 rfl
  have hInt13 : (46482263679760451098286658418282475924957196530045357733018076709521810115351556587753836324680244374024277214036598898703087030141586991188378726670730200141028092496187493 : Int) * 1099511627776 < ((1715725761537 : Int)+1) * ((8678436279296875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 3240197233041655965831290586003952484218766722278253967518060268366293314766013311720730987257057572737894939948610883601127642281679284134919188220558057372598497477394431 rfl
  have hBridge14 : (rdn q11EdgeS000G010082P03AtanPositive.lo) = N3.frac (1715725761537) 1099511627776 := root129_rdn_cert (1715725761537 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((8678436279296875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 8678436279296875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt16 : ((1715725761539 : Int)-1) * ((8678436279296875 * 2 ^ 520 : Nat) : Int) < (46482263679787542994309502495898706302572564231358199151823828737098172018367989695739877648084470781263295297073600967229582918850489393779759051040451511479201061497597851 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 26547657462573776295031457742888142019038873880587495824780055857305117724385067270861491674159984807175383064697981496095892053284181750316241088691287895210893466849509375 rfl
  have hInt17 : (46482263679787542994309502495898706302572564231358199151823828737098172018367989695739877648084470781263295297073600967229582918850489393779759051040451511479201061497597851 : Int) * 1099511627776 ≤ (1715725761539 : Int) * ((8678436279296875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 3240197069281114722088568498243010266132568738404393759517895592369699822897471178576266166005743022897685760862815150087984981283375326469048512372033704789106533150490624 rfl
  have hBridge18 : (rup q11EdgeS000G010082P03AtanPositive.hi) = N3.frac (1715725761539) 1099511627776 := root129_rup_cert (1715725761539 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G010082P03AtanValue.lo = N3.frac (1715725761537) (1099511627776) := rfl
  have hBridge20 : q11EdgeS000G010082P03AtanValue.hi = N3.frac (1715725761539) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1715725761537 : Int) * 1099511627776 = (1715725761537 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G010082P03AtanPositive.lo) = q11EdgeS000G010082P03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1715725761539 : Int) * 1099511627776 = (1715725761539 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G010082P03AtanPositive.hi) = q11EdgeS000G010082P03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G010082P03 : EV := ⟨⟨((-6219488691 : Rat) / 8589934592), ((-398047276221 : Rat) / 549755813888)⟩, ⟨((1269628243943 : Rat) / 2199023255552), ((317407060987 : Rat) / 549755813888)⟩, ⟨((1715725761537 : Rat) / 1099511627776), ((1715725761539 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS000G010082P03AtU_exact : edge q11EdgeS000G010082P03U q11EdgeS000G010082Y = q11EdgeS000G010082P03 := by
  refine q11Edge082_exact q11EdgeS000G010082P03U q11EdgeS000G010082Y q11EdgeS000G010082P03LogArgument q11EdgeS000G010082P03AtanArgument q11EdgeS000G010082P03LogValue q11EdgeS000G010082P03AtanValue q11EdgeS000G010082P03
    q11EdgeS000G010082P03LogArgument_exact q11EdgeS000G010082P03AtanArgument_exact q11EdgeS000G010082P03LogValue_exact q11EdgeS000G010082P03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G010082P03U = N3.frac (2226687150623113727199) (1250081075047582911250) := rfl
  have hBridge5 : q11EdgeS000G010082Y = N3.frac (18442682170000000) (1000064860038066329) := rfl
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
  have hInt17 : 0 < (1250081075047582911250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1250081075047582911249 rfl
  have hInt18 : (0 : Int) * 1250081075047582911250 ≤ (2226687150623113727199 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2226687150623113727199 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G010082P03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1000064860038066329 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1000064860038066328 rfl
  have hInt22 : (0 : Int) * 1000064860038066329 ≤ (18442682170000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 18442682170000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G010082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G010082P03LogValue.lo = N3.frac (1269628243943) (1099511627776) := rfl
  have hBridge25 : q11EdgeS000G010082P03LogValue.hi = N3.frac (317407060987) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1269628243943 : Int) * (2199023255552 : Int) = (1269628243943 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G010082P03LogValue.lo) = N3.frac (1269628243943) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (317407060987 : Int) * (549755813888 : Int) = (317407060987 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G010082P03LogValue.hi) = N3.frac (317407060987) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G010082P03AtanValue.lo = N3.frac (1715725761537) (1099511627776) := rfl
  have hBridge37 : q11EdgeS000G010082P03AtanValue.hi = N3.frac (1715725761539) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1269628243943 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-929395011609 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G010082P03LogValue.lo) - (1 : Rat)) = N3.frac (-929395011609) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1250081075047582911250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2748957355355079806805616885760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (2226687150623113727199 : Int) * (-929395011609 : Int) * (2748957355355079806805616885760000 : Int) = (-2069471930202979914073841864053191 : Int) * 1250081075047582911250 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS000G010082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G010082P03LogValue.lo) - (1 : Rat))) = N3.frac (-2069471930202979914073841864053191) (2748957355355079806805616885760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1000064860038066329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8590491735484624396267552768 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (18442682170000000 : Int) * (1715725761537 : Int) * (8590491735484624396267552768 : Int) = (247207694616469544494453125 : Int) * 1000064860038066329 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS000G010082Y * q11EdgeS000G010082P03AtanValue.lo) = N3.frac (247207694616469544494453125) (8590491735484624396267552768) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2748957355355079806805616885760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8590491735484624396267552768 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (2748957355355079806805616885760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-2069471930202979914073841864053191 : Int) * 8590491735484624396267552768 + (247207694616469544494453125 : Int) * 2748957355355079806805616885760000) * (2748957355355079806805616885760000 : Int) = (-1990365467925709659835616864053191 : Int) * 2748957355355079806805616885760000 * 8590491735484624396267552768 := rfl
  have hBridge57 : ((q11EdgeS000G010082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G010082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS000G010082Y * q11EdgeS000G010082P03AtanValue.lo)) = N3.frac (-1990365467925709659835616864053191) (2748957355355079806805616885760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((317407060987 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-232348752901 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G010082P03LogValue.hi) - (1 : Rat)) = N3.frac (-232348752901) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1250081075047582911250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (687239338838769951701404221440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (2226687150623113727199 : Int) * (-232348752901 : Int) * (687239338838769951701404221440000 : Int) = (-517367982547961619580181573854299 : Int) * 1250081075047582911250 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS000G010082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G010082P03LogValue.hi) - (1 : Rat))) = N3.frac (-517367982547961619580181573854299) (687239338838769951701404221440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1000064860038066329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8590491735484624396267552768 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (18442682170000000 : Int) * (1715725761539 : Int) * (8590491735484624396267552768 : Int) = (247207694616757711403359375 : Int) * 1000064860038066329 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS000G010082Y * q11EdgeS000G010082P03AtanValue.hi) = N3.frac (247207694616757711403359375) (8590491735484624396267552768) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (687239338838769951701404221440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8590491735484624396267552768 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (687239338838769951701404221440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-517367982547961619580181573854299 : Int) * 8590491735484624396267552768 + (247207694616757711403359375 : Int) * 687239338838769951701404221440000) * (687239338838769951701404221440000 : Int) = (-497591366978621002667912823854299 : Int) * 687239338838769951701404221440000 * 8590491735484624396267552768 := rfl
  have hBridge77 : ((q11EdgeS000G010082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G010082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS000G010082Y * q11EdgeS000G010082P03AtanValue.hi)) = N3.frac (-497591366978621002667912823854299) (687239338838769951701404221440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2748957355355079806805616885760000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-796094552448 : Int) * 2748957355355079806805616885760000 ≤ (-1990365467925709659835616864053191 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1903008596413532425458206883446784 rfl
  have hInt80 : (-1990365467925709659835616864053191 : Int) * 1099511627776 < ((-796094552448 : Int)+1) * 2748957355355079806805616885760000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 845948758941547381347410002313215 rfl
  have hBridge81 : (rdn ((q11EdgeS000G010082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G010082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS000G010082Y * q11EdgeS000G010082P03AtanValue.lo))) = N3.frac (-796094552448) 1099511627776 := root129_rdn_cert (-796094552448 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (687239338838769951701404221440000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-796094552442 : Int)-1) * 687239338838769951701404221440000 < (-497591366978621002667912823854299 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 125238401188052321402609232510975 rfl
  have hInt84 : (-497591366978621002667912823854299 : Int) * 1099511627776 ≤ (-796094552442 : Int) * 687239338838769951701404221440000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 562000937650717630298794988929024 rfl
  have hBridge85 : (rup ((q11EdgeS000G010082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G010082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS000G010082Y * q11EdgeS000G010082P03AtanValue.hi))) = N3.frac (-796094552442) 1099511627776 := root129_rup_cert (-796094552442 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G010082P03.g.lo = N3.frac (-6219488691) (8589934592) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-796094552448 : Int) * 8589934592 = (-6219488691 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G010082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G010082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS000G010082Y * q11EdgeS000G010082P03AtanValue.lo))) = q11EdgeS000G010082P03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G010082P03.g.hi = N3.frac (-398047276221) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-796094552442 : Int) * 549755813888 = (-398047276221 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G010082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G010082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS000G010082Y * q11EdgeS000G010082P03AtanValue.hi))) = q11EdgeS000G010082P03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G010082P03.l.lo = N3.frac (1269628243943) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1269628243943 : Int) * 2199023255552 = (1269628243943 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G010082P03LogValue.lo) = q11EdgeS000G010082P03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G010082P03.l.hi = N3.frac (317407060987) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (317407060987 : Int) * 549755813888 = (317407060987 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G010082P03LogValue.hi) = q11EdgeS000G010082P03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G010082P03.a.lo = N3.frac (1715725761537) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1715725761537 : Int) * 1099511627776 = (1715725761537 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS000G010082P03AtanValue.lo = q11EdgeS000G010082P03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G010082P03.a.hi = N3.frac (1715725761539) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1715725761539 : Int) * 1099511627776 = (1715725761539 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS000G010082P03AtanValue.hi = q11EdgeS000G010082P03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G010082P03_exact : edge (q11EdgeS000G010082X - pinnedEdge 3) q11EdgeS000G010082Y = q11EdgeS000G010082P03 := by
  rw [q11EdgeS000G010082P03U_exact]
  exact q11EdgeS000G010082P03AtU_exact

end Li2Lean.P0.Q11Data
end
