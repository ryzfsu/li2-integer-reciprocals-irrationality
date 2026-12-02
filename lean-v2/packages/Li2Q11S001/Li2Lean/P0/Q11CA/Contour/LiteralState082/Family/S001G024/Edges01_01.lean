/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S001G024.Coordinates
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
def q11EdgeS001G024082P01U : Rat := ((1268820338897402304527 : Rat) / 626532104155745802500)
def q11EdgeS001G024082P01LogArgument : Rat := ((1614926619526685437315591286422370444693729 : Rat) / 392542477537826306683243674996369006250000)
def q11EdgeS001G024082P01AtanArgument : Rat := ((1268820338897402304527 : Rat) / 70863016637500000000)
theorem q11EdgeS001G024082P01U_exact : q11EdgeS001G024082X - pinnedEdge 1 = q11EdgeS001G024082P01U := by
  have hBridge1 : q11EdgeS001G024082X = N3.frac (3007539755911613960929) (1253064208311491605000) := rfl
  have hBridge2 : pinnedEdge 1 = N3.frac (12) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1253064208311491605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (626532104155745802500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3007539755911613960929 : Int) * 32 - (12 : Int) * 1253064208311491605000) * (626532104155745802500 : Int) = (1268820338897402304527 : Int) * 1253064208311491605000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G024082X - pinnedEdge 1) = N3.frac (1268820338897402304527) (626532104155745802500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G024082P01U = N3.frac (1268820338897402304527) (626532104155745802500) := rfl
  have hInt9 : (626532104155745802500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (626532104155745802500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1268820338897402304527 : Int) * 626532104155745802500 = (1268820338897402304527 : Int) * 626532104155745802500 := rfl
  have hBridge12 : (q11EdgeS001G024082X - pinnedEdge 1) = q11EdgeS001G024082P01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G024082P01LogArgument_exact : q11EdgeS001G024082P01U ^ 2 + q11EdgeS001G024082Y ^ 2 = q11EdgeS001G024082P01LogArgument := by
  have hBridge1 : q11EdgeS001G024082P01U = N3.frac (1268820338897402304527) (626532104155745802500) := rfl
  have hInt2 : (626532104155745802500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (626532104155745802500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (392542477537826306683243674996369006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1268820338897402304527 : Int) * (1268820338897402304527 : Int) * (392542477537826306683243674996369006250000 : Int) = (1609905052399718835509185036422370444693729 : Int) * 626532104155745802500 * 626532104155745802500 := rfl
  have hBridge6 : (q11EdgeS001G024082P01U * q11EdgeS001G024082P01U) = N3.frac (1609905052399718835509185036422370444693729) (392542477537826306683243674996369006250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G024082P01U ^ 2) = (q11EdgeS001G024082P01U * q11EdgeS001G024082P01U) := pow_two q11EdgeS001G024082P01U
  have hBridge8 : (q11EdgeS001G024082P01U ^ 2) = N3.frac (1609905052399718835509185036422370444693729) (392542477537826306683243674996369006250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G024082Y = N3.frac (28345206655000000) (250612841662298321) := rfl
  have hInt10 : (250612841662298321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (250612841662298321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (62806796406052209069318987999419041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (28345206655000000 : Int) * (28345206655000000 : Int) * (62806796406052209069318987999419041 : Int) = (803450740314656289025000000000000 : Int) * 250612841662298321 * 250612841662298321 := rfl
  have hBridge14 : (q11EdgeS001G024082Y * q11EdgeS001G024082Y) = N3.frac (803450740314656289025000000000000) (62806796406052209069318987999419041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G024082Y ^ 2) = (q11EdgeS001G024082Y * q11EdgeS001G024082Y) := pow_two q11EdgeS001G024082Y
  have hBridge16 : (q11EdgeS001G024082Y ^ 2) = N3.frac (803450740314656289025000000000000) (62806796406052209069318987999419041) := hBridge15.trans hBridge14
  have hInt17 : (392542477537826306683243674996369006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (62806796406052209069318987999419041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (392542477537826306683243674996369006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((1609905052399718835509185036422370444693729 : Int) * 62806796406052209069318987999419041 + (803450740314656289025000000000000 : Int) * 392542477537826306683243674996369006250000) * (392542477537826306683243674996369006250000 : Int) = (1614926619526685437315591286422370444693729 : Int) * 392542477537826306683243674996369006250000 * 62806796406052209069318987999419041 := rfl
  have hBridge21 : ((q11EdgeS001G024082P01U ^ 2) + (q11EdgeS001G024082Y ^ 2)) = N3.frac (1614926619526685437315591286422370444693729) (392542477537826306683243674996369006250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G024082P01LogArgument = N3.frac (1614926619526685437315591286422370444693729) (392542477537826306683243674996369006250000) := rfl
  have hInt23 : (392542477537826306683243674996369006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (392542477537826306683243674996369006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1614926619526685437315591286422370444693729 : Int) * 392542477537826306683243674996369006250000 = (1614926619526685437315591286422370444693729 : Int) * 392542477537826306683243674996369006250000 := rfl
  have hBridge26 : ((q11EdgeS001G024082P01U ^ 2) + (q11EdgeS001G024082Y ^ 2)) = q11EdgeS001G024082P01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G024082P01AtanArgument_exact : q11EdgeS001G024082P01U / q11EdgeS001G024082Y = q11EdgeS001G024082P01AtanArgument := by
  have hBridge1 : q11EdgeS001G024082P01U = N3.frac (1268820338897402304527) (626532104155745802500) := rfl
  have hBridge2 : q11EdgeS001G024082Y = N3.frac (28345206655000000) (250612841662298321) := rfl
  have hInt3 : (626532104155745802500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (250612841662298321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (70863016637500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (28345206655000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1268820338897402304527 : Int) * 250612841662298321 * (70863016637500000000 : Int) = (1268820338897402304527 : Int) * 626532104155745802500 * (28345206655000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G024082P01U / q11EdgeS001G024082Y) = N3.frac (1268820338897402304527) (70863016637500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G024082P01AtanArgument = N3.frac (1268820338897402304527) (70863016637500000000) := rfl
  have hInt10 : (70863016637500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (70863016637500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1268820338897402304527 : Int) * 70863016637500000000 = (1268820338897402304527 : Int) * 70863016637500000000 := rfl
  have hBridge13 : (q11EdgeS001G024082P01U / q11EdgeS001G024082Y) = q11EdgeS001G024082P01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G024082P01LogK : Int := 2
def q11EdgeS001G024082P01LogDown : Rat := ((282713129435 : Rat) / 274877906944)
def q11EdgeS001G024082P01LogUp : Rat := ((1130852517741 : Rat) / 1099511627776)
def q11EdgeS001G024082P01LogY : Rat := ((7835222491 : Rat) / 557591036379)
theorem q11EdgeS001G024082P01LogK_exact : logRed q11EdgeS001G024082P01LogArgument = q11EdgeS001G024082P01LogK := by
  have hBridge1 : q11EdgeS001G024082P01LogArgument = N3.frac (1614926619526685437315591286422370444693729) (392542477537826306683243674996369006250000) := rfl
  have hInt2 : (392542477537826306683243674996369006250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-96802180665961087143571089748959631333631 : Int) * 1614926619526685437315591286422370444693729 + (398245864667290269219966749827165550964098 : Int) * 392542477537826306683243674996369006250000 = 1 := rfl
  have hBridge4 : q11EdgeS001G024082P01LogArgument.num = (1614926619526685437315591286422370444693729 : Int) ∧ q11EdgeS001G024082P01LogArgument.den = (392542477537826306683243674996369006250000 : Nat) := N3.canonical hInt2 (-96802180665961087143571089748959631333631) (398245864667290269219966749827165550964098) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 140 ≤ 1614926619526685437315591286422370444693729 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (1614926619526685437315591286422370444693729 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 1614926619526685437315591286422370444693729 = 140 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 138 ≤ 392542477537826306683243674996369006250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (392542477537826306683243674996369006250000 : Nat) < 2 ^ (138 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 392542477537826306683243674996369006250000 = 138 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (392542477537826306683243674996369006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1570169910151305226732974699985476025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1614926619526685437315591286422370444693729 : Int) * 1 * (1570169910151305226732974699985476025000000 : Int) = (1614926619526685437315591286422370444693729 : Int) * 392542477537826306683243674996369006250000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS001G024082P01LogArgument / pow2z (2 : Int)) = N3.frac (1614926619526685437315591286422370444693729) (1570169910151305226732974699985476025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (1570169910151305226732974699985476025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1570169910151305226732974699985476024999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (1614926619526685437315591286422370444693729 : Int) * 3 ≤ (4 : Int) * 1570169910151305226732974699985476025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1435899782025164594985124940674792765918813 rfl
  have hBridge42 : (q11EdgeS001G024082P01LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (1570169910151305226732974699985476025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1570169910151305226732974699985476024999999 rfl
  have hInt45 : (2 : Int) * 1570169910151305226732974699985476025000000 ≤ (1614926619526685437315591286422370444693729 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1704440038277445858480824459296159284081187 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS001G024082P01LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (140 : Int) - 138 = 2 := rfl
  have he : (Nat.log2 q11EdgeS001G024082P01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G024082P01LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1614926619526685437315591286422370444693729 : Int) - (Nat.log2 392542477537826306683243674996369006250000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS001G024082P01LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS001G024082P01LogDown_exact : rdn (q11EdgeS001G024082P01LogArgument / pow2z q11EdgeS001G024082P01LogK) = q11EdgeS001G024082P01LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G024082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G024082P01LogK]
  have hBridge8 : pow2z q11EdgeS001G024082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G024082P01LogArgument = N3.frac (1614926619526685437315591286422370444693729) (392542477537826306683243674996369006250000) := rfl
  have hInt10 : (392542477537826306683243674996369006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1570169910151305226732974699985476025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1614926619526685437315591286422370444693729 : Int) * 1 * (1570169910151305226732974699985476025000000 : Int) = (1614926619526685437315591286422370444693729 : Int) * 392542477537826306683243674996369006250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G024082P01LogArgument / pow2z q11EdgeS001G024082P01LogK) = N3.frac (1614926619526685437315591286422370444693729) (1570169910151305226732974699985476025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1570169910151305226732974699985476025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1130852517740 : Int) * 1570169910151305226732974699985476025000000 ≤ (1614926619526685437315591286422370444693729 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 385831854574192999885670802017771069416704 rfl
  have hInt18 : (1614926619526685437315591286422370444693729 : Int) * 1099511627776 < ((1130852517740 : Int)+1) * 1570169910151305226732974699985476025000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1184338055577112226847303897967704955583295 rfl
  have hBridge19 : (rdn (q11EdgeS001G024082P01LogArgument / pow2z q11EdgeS001G024082P01LogK)) = N3.frac (1130852517740) 1099511627776 := root129_rdn_cert (1130852517740 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G024082P01LogDown = N3.frac (282713129435) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1130852517740 : Int) * 274877906944 = (282713129435 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G024082P01LogArgument / pow2z q11EdgeS001G024082P01LogK)) = q11EdgeS001G024082P01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G024082P01LogUp_exact : rup (q11EdgeS001G024082P01LogArgument / pow2z q11EdgeS001G024082P01LogK) = q11EdgeS001G024082P01LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G024082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G024082P01LogK]
  have hBridge8 : pow2z q11EdgeS001G024082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G024082P01LogArgument = N3.frac (1614926619526685437315591286422370444693729) (392542477537826306683243674996369006250000) := rfl
  have hInt10 : (392542477537826306683243674996369006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1570169910151305226732974699985476025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1614926619526685437315591286422370444693729 : Int) * 1 * (1570169910151305226732974699985476025000000 : Int) = (1614926619526685437315591286422370444693729 : Int) * 392542477537826306683243674996369006250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G024082P01LogArgument / pow2z q11EdgeS001G024082P01LogK) = N3.frac (1614926619526685437315591286422370444693729) (1570169910151305226732974699985476025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1570169910151305226732974699985476025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1130852517741 : Int)-1) * 1570169910151305226732974699985476025000000 < (1614926619526685437315591286422370444693729 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 385831854574192999885670802017771069416703 rfl
  have hInt18 : (1614926619526685437315591286422370444693729 : Int) * 1099511627776 ≤ (1130852517741 : Int) * 1570169910151305226732974699985476025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1184338055577112226847303897967704955583296 rfl
  have hBridge19 : (rup (q11EdgeS001G024082P01LogArgument / pow2z q11EdgeS001G024082P01LogK)) = N3.frac (1130852517741) 1099511627776 := root129_rup_cert (1130852517741 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G024082P01LogUp = N3.frac (1130852517741) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1130852517741 : Int) * 1099511627776 = (1130852517741 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G024082P01LogArgument / pow2z q11EdgeS001G024082P01LogK)) = q11EdgeS001G024082P01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G024082P01LogY_exact : logCoordinate q11EdgeS001G024082P01LogDown = q11EdgeS001G024082P01LogY := by
  have hBridge1 : q11EdgeS001G024082P01LogDown = N3.frac (282713129435) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((282713129435 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (7835222491 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS001G024082P01LogDown - (1 : Rat)) = N3.frac (7835222491) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((282713129435 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (557591036379 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS001G024082P01LogDown + (1 : Rat)) = N3.frac (557591036379) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (557591036379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (557591036379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7835222491 : Int) * 274877906944 * (557591036379 : Int) = (7835222491 : Int) * 274877906944 * (557591036379 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G024082P01LogDown - (1 : Rat)) / (q11EdgeS001G024082P01LogDown + (1 : Rat))) = N3.frac (7835222491) (557591036379) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G024082P01LogDown = ((q11EdgeS001G024082P01LogDown - (1 : Rat)) / (q11EdgeS001G024082P01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G024082P01LogDown = N3.frac (7835222491) (557591036379) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G024082P01LogY = N3.frac (7835222491) (557591036379) := rfl
  have hInt23 : (557591036379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (557591036379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7835222491 : Int) * 557591036379 = (7835222491 : Int) * 557591036379 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G024082P01LogDown = q11EdgeS001G024082P01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G024082P01LogH0 : Rat := ((372842917696467167976083753965183257696177582268767749618364289972651813491634715565001736947411582627016842696588593124 : Rat) / 372818376337259431688868091804553646183898826989407515542549208198486282834496645989789925115234494005558195997205755795)
def q11EdgeS001G024082P01LogH1 : Rat := ((399756878764035353052693200604427984048416962015036310390193583218949823418788834363581219143609 : Rat) / 1199128550925734145585375961142325265310870739055520973550698621347676972509914848781538432353995)
def q11EdgeS001G024082P01LogH2 : Rat := ((771481347033886587162885198904481007040858712063971319825400780400117024 : Rat) / 3856862678744375178234808528753313617065534917904497443809644329741824195)
def q11EdgeS001G024082P01LogH3 : Rat := ((354487779607655961567320399479499113355153623277 : Rat) / 2481033365639964265171293992889874350477029457279)
def q11EdgeS001G024082P01LogH4 : Rat := ((126686589583541909850140 : Rat) / 1139995134117426771916017)
def q11EdgeS001G024082P01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G024082P01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G024082P01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G024082P01LogP1 : Rat := ((61390711483472245081 : Rat) / 310907763850207301431641)
def q11EdgeS001G024082P01LogP2 : Rat := ((3768819456446930982323096945662528696561 : Rat) / 96663637622336270071608856865839260408195952881)
def q11EdgeS001G024082P01LogP3 : Rat := ((231370507884030230686095174572155407980059658772935273866441 : Rat) / 30053475418787339051180326198077768444666505853801278782932293478507721)
def q11EdgeS001G024082P01LogP4 : Rat := ((14204000095292940299536706996934514318031534999842830526910326486056817613226721 : Rat) / 9343858838382343991574358138771365703721070693939124469226223023488391993583752068427572200161)
def q11EdgeS001G024082P01LogP5 : Rat := ((871993671761341173471127200127197010401247076136782121230171833208297352249898660781497722530009401 : Rat) / 2905078257173450117056115001074443996238172677839539082149734089858334671437636202517843572326502550692661267510694201)
def q11EdgeS001G024082P01LogP6 : Rat := ((53532311918514095135847045548936860082828480676990420216445435886923475310663720473010352913763945861346151497506006481 : Rat) / 903211384747654824365178657339816761924524347770895795560385183876575006966355031370893614132559529708567956995101616851019670438145056613841)
theorem q11EdgeS001G024082P01LogH6_exact : hsum (q11EdgeS001G024082P01LogY ^ 2) 6 0 = q11EdgeS001G024082P01LogH6 := by
  have hBridge1 : q11EdgeS001G024082P01LogY = N3.frac (7835222491) (557591036379) := rfl
  have hInt2 : (557591036379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (557591036379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (310907763850207301431641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (7835222491 : Int) * (7835222491 : Int) * (310907763850207301431641 : Int) = (61390711483472245081 : Int) * 557591036379 * 557591036379 := rfl
  have hBridge6 : (q11EdgeS001G024082P01LogY * q11EdgeS001G024082P01LogY) = N3.frac (61390711483472245081) (310907763850207301431641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G024082P01LogY ^ 2) = (q11EdgeS001G024082P01LogY * q11EdgeS001G024082P01LogY) := pow_two q11EdgeS001G024082P01LogY
  have hBridge8 : (q11EdgeS001G024082P01LogY ^ 2) = N3.frac (61390711483472245081) (310907763850207301431641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G024082P01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G024082P01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G024082P01LogH5_exact : hsum (q11EdgeS001G024082P01LogY ^ 2) 5 1 = q11EdgeS001G024082P01LogH5 := by
  have hBridge1 : q11EdgeS001G024082P01LogY = N3.frac (7835222491) (557591036379) := rfl
  have hInt2 : (557591036379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (557591036379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (310907763850207301431641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (7835222491 : Int) * (7835222491 : Int) * (310907763850207301431641 : Int) = (61390711483472245081 : Int) * 557591036379 * 557591036379 := rfl
  have hBridge6 : (q11EdgeS001G024082P01LogY * q11EdgeS001G024082P01LogY) = N3.frac (61390711483472245081) (310907763850207301431641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G024082P01LogY ^ 2) = (q11EdgeS001G024082P01LogY * q11EdgeS001G024082P01LogY) := pow_two q11EdgeS001G024082P01LogY
  have hBridge8 : (q11EdgeS001G024082P01LogY ^ 2) = N3.frac (61390711483472245081) (310907763850207301431641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G024082P01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G024082P01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (310907763850207301431641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (61390711483472245081 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 310907763850207301431641 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G024082P01LogY ^ 2) * q11EdgeS001G024082P01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G024082P01LogY ^ 2) * q11EdgeS001G024082P01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G024082P01LogY ^ 2) * q11EdgeS001G024082P01LogH6)) = q11EdgeS001G024082P01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G024082P01LogY ^ 2) 5 0 q11EdgeS001G024082P01LogH6 q11EdgeS001G024082P01LogH5 q11EdgeS001G024082P01LogH6_exact hBridge32
theorem q11EdgeS001G024082P01LogH4_exact : hsum (q11EdgeS001G024082P01LogY ^ 2) 4 2 = q11EdgeS001G024082P01LogH4 := by
  have hBridge1 : q11EdgeS001G024082P01LogY = N3.frac (7835222491) (557591036379) := rfl
  have hInt2 : (557591036379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (557591036379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (310907763850207301431641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (7835222491 : Int) * (7835222491 : Int) * (310907763850207301431641 : Int) = (61390711483472245081 : Int) * 557591036379 * 557591036379 := rfl
  have hBridge6 : (q11EdgeS001G024082P01LogY * q11EdgeS001G024082P01LogY) = N3.frac (61390711483472245081) (310907763850207301431641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G024082P01LogY ^ 2) = (q11EdgeS001G024082P01LogY * q11EdgeS001G024082P01LogY) := pow_two q11EdgeS001G024082P01LogY
  have hBridge8 : (q11EdgeS001G024082P01LogY ^ 2) = N3.frac (61390711483472245081) (310907763850207301431641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G024082P01LogH4 = N3.frac (126686589583541909850140) (1139995134117426771916017) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G024082P01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (310907763850207301431641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3419985402352280315748051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (61390711483472245081 : Int) * (1 : Int) * (3419985402352280315748051 : Int) = (61390711483472245081 : Int) * 310907763850207301431641 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G024082P01LogY ^ 2) * q11EdgeS001G024082P01LogH5) = N3.frac (61390711483472245081) (3419985402352280315748051) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3419985402352280315748051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1139995134117426771916017 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3419985402352280315748051 + (61390711483472245081 : Int) * 9) * (1139995134117426771916017 : Int) = (126686589583541909850140 : Int) * 9 * 3419985402352280315748051 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G024082P01LogY ^ 2) * q11EdgeS001G024082P01LogH5)) = N3.frac (126686589583541909850140) (1139995134117426771916017) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1139995134117426771916017 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1139995134117426771916017 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (126686589583541909850140 : Int) * 1139995134117426771916017 = (126686589583541909850140 : Int) * 1139995134117426771916017 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G024082P01LogY ^ 2) * q11EdgeS001G024082P01LogH5)) = q11EdgeS001G024082P01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G024082P01LogY ^ 2) 4 1 q11EdgeS001G024082P01LogH5 q11EdgeS001G024082P01LogH4 q11EdgeS001G024082P01LogH5_exact hBridge32
theorem q11EdgeS001G024082P01LogH3_exact : hsum (q11EdgeS001G024082P01LogY ^ 2) 3 3 = q11EdgeS001G024082P01LogH3 := by
  have hBridge1 : q11EdgeS001G024082P01LogY = N3.frac (7835222491) (557591036379) := rfl
  have hInt2 : (557591036379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (557591036379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (310907763850207301431641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (7835222491 : Int) * (7835222491 : Int) * (310907763850207301431641 : Int) = (61390711483472245081 : Int) * 557591036379 * 557591036379 := rfl
  have hBridge6 : (q11EdgeS001G024082P01LogY * q11EdgeS001G024082P01LogY) = N3.frac (61390711483472245081) (310907763850207301431641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G024082P01LogY ^ 2) = (q11EdgeS001G024082P01LogY * q11EdgeS001G024082P01LogY) := pow_two q11EdgeS001G024082P01LogY
  have hBridge8 : (q11EdgeS001G024082P01LogY ^ 2) = N3.frac (61390711483472245081) (310907763850207301431641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G024082P01LogH3 = N3.frac (354487779607655961567320399479499113355153623277) (2481033365639964265171293992889874350477029457279) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G024082P01LogH4 = N3.frac (126686589583541909850140) (1139995134117426771916017) := rfl
  have hInt19 : (310907763850207301431641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1139995134117426771916017 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (354433337948566323595899141841410621496718493897 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (61390711483472245081 : Int) * (126686589583541909850140 : Int) * (354433337948566323595899141841410621496718493897 : Int) = (7777379869948281631608234012641694062161340 : Int) * 310907763850207301431641 * 1139995134117426771916017 := rfl
  have hBridge23 : ((q11EdgeS001G024082P01LogY ^ 2) * q11EdgeS001G024082P01LogH4) = N3.frac (7777379869948281631608234012641694062161340) (354433337948566323595899141841410621496718493897) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (354433337948566323595899141841410621496718493897 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2481033365639964265171293992889874350477029457279 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 354433337948566323595899141841410621496718493897 + (7777379869948281631608234012641694062161340 : Int) * 7) * (2481033365639964265171293992889874350477029457279 : Int) = (354487779607655961567320399479499113355153623277 : Int) * 7 * 354433337948566323595899141841410621496718493897 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G024082P01LogY ^ 2) * q11EdgeS001G024082P01LogH4)) = N3.frac (354487779607655961567320399479499113355153623277) (2481033365639964265171293992889874350477029457279) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2481033365639964265171293992889874350477029457279 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2481033365639964265171293992889874350477029457279 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (354487779607655961567320399479499113355153623277 : Int) * 2481033365639964265171293992889874350477029457279 = (354487779607655961567320399479499113355153623277 : Int) * 2481033365639964265171293992889874350477029457279 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G024082P01LogY ^ 2) * q11EdgeS001G024082P01LogH4)) = q11EdgeS001G024082P01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G024082P01LogY ^ 2) 3 2 q11EdgeS001G024082P01LogH4 q11EdgeS001G024082P01LogH3 q11EdgeS001G024082P01LogH4_exact hBridge32
theorem q11EdgeS001G024082P01LogH2_exact : hsum (q11EdgeS001G024082P01LogY ^ 2) 2 4 = q11EdgeS001G024082P01LogH2 := by
  have hBridge1 : q11EdgeS001G024082P01LogY = N3.frac (7835222491) (557591036379) := rfl
  have hInt2 : (557591036379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (557591036379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (310907763850207301431641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (7835222491 : Int) * (7835222491 : Int) * (310907763850207301431641 : Int) = (61390711483472245081 : Int) * 557591036379 * 557591036379 := rfl
  have hBridge6 : (q11EdgeS001G024082P01LogY * q11EdgeS001G024082P01LogY) = N3.frac (61390711483472245081) (310907763850207301431641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G024082P01LogY ^ 2) = (q11EdgeS001G024082P01LogY * q11EdgeS001G024082P01LogY) := pow_two q11EdgeS001G024082P01LogY
  have hBridge8 : (q11EdgeS001G024082P01LogY ^ 2) = N3.frac (61390711483472245081) (310907763850207301431641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G024082P01LogH2 = N3.frac (771481347033886587162885198904481007040858712063971319825400780400117024) (3856862678744375178234808528753313617065534917904497443809644329741824195) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G024082P01LogH3 = N3.frac (354487779607655961567320399479499113355153623277) (2481033365639964265171293992889874350477029457279) := rfl
  have hInt19 : (310907763850207301431641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2481033365639964265171293992889874350477029457279 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (771372535748875035646961705750662723413106983580899488761928865948364839 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (61390711483472245081 : Int) * (354487779607655961567320399479499113355153623277 : Int) * (771372535748875035646961705750662723413106983580899488761928865948364839 : Int) = (21762257002310303184698630763656725550345696614366212694382890350437 : Int) * 310907763850207301431641 * 2481033365639964265171293992889874350477029457279 := rfl
  have hBridge23 : ((q11EdgeS001G024082P01LogY ^ 2) * q11EdgeS001G024082P01LogH3) = N3.frac (21762257002310303184698630763656725550345696614366212694382890350437) (771372535748875035646961705750662723413106983580899488761928865948364839) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (771372535748875035646961705750662723413106983580899488761928865948364839 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3856862678744375178234808528753313617065534917904497443809644329741824195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 771372535748875035646961705750662723413106983580899488761928865948364839 + (21762257002310303184698630763656725550345696614366212694382890350437 : Int) * 5) * (3856862678744375178234808528753313617065534917904497443809644329741824195 : Int) = (771481347033886587162885198904481007040858712063971319825400780400117024 : Int) * 5 * 771372535748875035646961705750662723413106983580899488761928865948364839 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G024082P01LogY ^ 2) * q11EdgeS001G024082P01LogH3)) = N3.frac (771481347033886587162885198904481007040858712063971319825400780400117024) (3856862678744375178234808528753313617065534917904497443809644329741824195) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3856862678744375178234808528753313617065534917904497443809644329741824195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3856862678744375178234808528753313617065534917904497443809644329741824195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (771481347033886587162885198904481007040858712063971319825400780400117024 : Int) * 3856862678744375178234808528753313617065534917904497443809644329741824195 = (771481347033886587162885198904481007040858712063971319825400780400117024 : Int) * 3856862678744375178234808528753313617065534917904497443809644329741824195 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G024082P01LogY ^ 2) * q11EdgeS001G024082P01LogH3)) = q11EdgeS001G024082P01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G024082P01LogY ^ 2) 2 3 q11EdgeS001G024082P01LogH3 q11EdgeS001G024082P01LogH2 q11EdgeS001G024082P01LogH3_exact hBridge32
theorem q11EdgeS001G024082P01LogH1_exact : hsum (q11EdgeS001G024082P01LogY ^ 2) 1 5 = q11EdgeS001G024082P01LogH1 := by
  have hBridge1 : q11EdgeS001G024082P01LogY = N3.frac (7835222491) (557591036379) := rfl
  have hInt2 : (557591036379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (557591036379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (310907763850207301431641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (7835222491 : Int) * (7835222491 : Int) * (310907763850207301431641 : Int) = (61390711483472245081 : Int) * 557591036379 * 557591036379 := rfl
  have hBridge6 : (q11EdgeS001G024082P01LogY * q11EdgeS001G024082P01LogY) = N3.frac (61390711483472245081) (310907763850207301431641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G024082P01LogY ^ 2) = (q11EdgeS001G024082P01LogY * q11EdgeS001G024082P01LogY) := pow_two q11EdgeS001G024082P01LogY
  have hBridge8 : (q11EdgeS001G024082P01LogY ^ 2) = N3.frac (61390711483472245081) (310907763850207301431641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G024082P01LogH1 = N3.frac (399756878764035353052693200604427984048416962015036310390193583218949823418788834363581219143609) (1199128550925734145585375961142325265310870739055520973550698621347676972509914848781538432353995) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G024082P01LogH2 = N3.frac (771481347033886587162885198904481007040858712063971319825400780400117024) (3856862678744375178234808528753313617065534917904497443809644329741824195) := rfl
  have hInt19 : (310907763850207301431641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3856862678744375178234808528753313617065534917904497443809644329741824195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1199128550925734145585375961142325265310870739055520973550698621347676972509914848781538432353995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (61390711483472245081 : Int) * (771481347033886587162885198904481007040858712063971319825400780400117024 : Int) * (1199128550925734145585375961142325265310870739055520973550698621347676972509914848781538432353995 : Int) = (47361788790637857567880223652895611460048996529319206627376103057499248817218103068408358944 : Int) * 310907763850207301431641 * 3856862678744375178234808528753313617065534917904497443809644329741824195 := rfl
  have hBridge23 : ((q11EdgeS001G024082P01LogY ^ 2) * q11EdgeS001G024082P01LogH2) = N3.frac (47361788790637857567880223652895611460048996529319206627376103057499248817218103068408358944) (1199128550925734145585375961142325265310870739055520973550698621347676972509914848781538432353995) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1199128550925734145585375961142325265310870739055520973550698621347676972509914848781538432353995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1199128550925734145585375961142325265310870739055520973550698621347676972509914848781538432353995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1199128550925734145585375961142325265310870739055520973550698621347676972509914848781538432353995 + (47361788790637857567880223652895611460048996529319206627376103057499248817218103068408358944 : Int) * 3) * (1199128550925734145585375961142325265310870739055520973550698621347676972509914848781538432353995 : Int) = (399756878764035353052693200604427984048416962015036310390193583218949823418788834363581219143609 : Int) * 3 * 1199128550925734145585375961142325265310870739055520973550698621347676972509914848781538432353995 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G024082P01LogY ^ 2) * q11EdgeS001G024082P01LogH2)) = N3.frac (399756878764035353052693200604427984048416962015036310390193583218949823418788834363581219143609) (1199128550925734145585375961142325265310870739055520973550698621347676972509914848781538432353995) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1199128550925734145585375961142325265310870739055520973550698621347676972509914848781538432353995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1199128550925734145585375961142325265310870739055520973550698621347676972509914848781538432353995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (399756878764035353052693200604427984048416962015036310390193583218949823418788834363581219143609 : Int) * 1199128550925734145585375961142325265310870739055520973550698621347676972509914848781538432353995 = (399756878764035353052693200604427984048416962015036310390193583218949823418788834363581219143609 : Int) * 1199128550925734145585375961142325265310870739055520973550698621347676972509914848781538432353995 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G024082P01LogY ^ 2) * q11EdgeS001G024082P01LogH2)) = q11EdgeS001G024082P01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G024082P01LogY ^ 2) 1 4 q11EdgeS001G024082P01LogH2 q11EdgeS001G024082P01LogH1 q11EdgeS001G024082P01LogH2_exact hBridge32
theorem q11EdgeS001G024082P01LogH0_exact : hsum (q11EdgeS001G024082P01LogY ^ 2) 0 6 = q11EdgeS001G024082P01LogH0 := by
  have hBridge1 : q11EdgeS001G024082P01LogY = N3.frac (7835222491) (557591036379) := rfl
  have hInt2 : (557591036379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (557591036379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (310907763850207301431641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (7835222491 : Int) * (7835222491 : Int) * (310907763850207301431641 : Int) = (61390711483472245081 : Int) * 557591036379 * 557591036379 := rfl
  have hBridge6 : (q11EdgeS001G024082P01LogY * q11EdgeS001G024082P01LogY) = N3.frac (61390711483472245081) (310907763850207301431641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G024082P01LogY ^ 2) = (q11EdgeS001G024082P01LogY * q11EdgeS001G024082P01LogY) := pow_two q11EdgeS001G024082P01LogY
  have hBridge8 : (q11EdgeS001G024082P01LogY ^ 2) = N3.frac (61390711483472245081) (310907763850207301431641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G024082P01LogH0 = N3.frac (372842917696467167976083753965183257696177582268767749618364289972651813491634715565001736947411582627016842696588593124) (372818376337259431688868091804553646183898826989407515542549208198486282834496645989789925115234494005558195997205755795) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G024082P01LogH1 = N3.frac (399756878764035353052693200604427984048416962015036310390193583218949823418788834363581219143609) (1199128550925734145585375961142325265310870739055520973550698621347676972509914848781538432353995) := rfl
  have hInt19 : (310907763850207301431641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1199128550925734145585375961142325265310870739055520973550698621347676972509914848781538432353995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (372818376337259431688868091804553646183898826989407515542549208198486282834496645989789925115234494005558195997205755795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (61390711483472245081 : Int) * (399756878764035353052693200604427984048416962015036310390193583218949823418788834363581219143609 : Int) * (372818376337259431688868091804553646183898826989407515542549208198486282834496645989789925115234494005558195997205755795 : Int) = (24541359207736287215662160629611512278755279360234075815081774165530657138069575211811832177088621458646699382837329 : Int) * 310907763850207301431641 * 1199128550925734145585375961142325265310870739055520973550698621347676972509914848781538432353995 := rfl
  have hBridge23 : ((q11EdgeS001G024082P01LogY ^ 2) * q11EdgeS001G024082P01LogH1) = N3.frac (24541359207736287215662160629611512278755279360234075815081774165530657138069575211811832177088621458646699382837329) (372818376337259431688868091804553646183898826989407515542549208198486282834496645989789925115234494005558195997205755795) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (372818376337259431688868091804553646183898826989407515542549208198486282834496645989789925115234494005558195997205755795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (372818376337259431688868091804553646183898826989407515542549208198486282834496645989789925115234494005558195997205755795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 372818376337259431688868091804553646183898826989407515542549208198486282834496645989789925115234494005558195997205755795 + (24541359207736287215662160629611512278755279360234075815081774165530657138069575211811832177088621458646699382837329 : Int) * 1) * (372818376337259431688868091804553646183898826989407515542549208198486282834496645989789925115234494005558195997205755795 : Int) = (372842917696467167976083753965183257696177582268767749618364289972651813491634715565001736947411582627016842696588593124 : Int) * 1 * 372818376337259431688868091804553646183898826989407515542549208198486282834496645989789925115234494005558195997205755795 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G024082P01LogY ^ 2) * q11EdgeS001G024082P01LogH1)) = N3.frac (372842917696467167976083753965183257696177582268767749618364289972651813491634715565001736947411582627016842696588593124) (372818376337259431688868091804553646183898826989407515542549208198486282834496645989789925115234494005558195997205755795) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (372818376337259431688868091804553646183898826989407515542549208198486282834496645989789925115234494005558195997205755795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (372818376337259431688868091804553646183898826989407515542549208198486282834496645989789925115234494005558195997205755795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (372842917696467167976083753965183257696177582268767749618364289972651813491634715565001736947411582627016842696588593124 : Int) * 372818376337259431688868091804553646183898826989407515542549208198486282834496645989789925115234494005558195997205755795 = (372842917696467167976083753965183257696177582268767749618364289972651813491634715565001736947411582627016842696588593124 : Int) * 372818376337259431688868091804553646183898826989407515542549208198486282834496645989789925115234494005558195997205755795 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G024082P01LogY ^ 2) * q11EdgeS001G024082P01LogH1)) = q11EdgeS001G024082P01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G024082P01LogY ^ 2) 0 5 q11EdgeS001G024082P01LogH1 q11EdgeS001G024082P01LogH0 q11EdgeS001G024082P01LogH1_exact hBridge32
theorem q11EdgeS001G024082P01LogP0_exact : (q11EdgeS001G024082P01LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G024082P01LogP0 := by
  have hBridge1 : q11EdgeS001G024082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G024082P01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G024082P01LogP1_exact : (q11EdgeS001G024082P01LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G024082P01LogP1 := by
  have hBridge1 : q11EdgeS001G024082P01LogP1 = N3.frac (61390711483472245081) (310907763850207301431641) := rfl
  have hBridge2 : q11EdgeS001G024082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G024082P01LogY = N3.frac (7835222491) (557591036379) := rfl
  have hInt4 : (557591036379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (557591036379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (310907763850207301431641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (7835222491 : Int) * (7835222491 : Int) * (310907763850207301431641 : Int) = (61390711483472245081 : Int) * 557591036379 * 557591036379 := rfl
  have hBridge8 : (q11EdgeS001G024082P01LogY * q11EdgeS001G024082P01LogY) = N3.frac (61390711483472245081) (310907763850207301431641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G024082P01LogY ^ 2) = (q11EdgeS001G024082P01LogY * q11EdgeS001G024082P01LogY) := pow_two q11EdgeS001G024082P01LogY
  have hBridge10 : (q11EdgeS001G024082P01LogY ^ 2) = N3.frac (61390711483472245081) (310907763850207301431641) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (310907763850207301431641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (310907763850207301431641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (61390711483472245081 : Int) * (310907763850207301431641 : Int) = (61390711483472245081 : Int) * 1 * 310907763850207301431641 := rfl
  have hBridge15 : (q11EdgeS001G024082P01LogP0 * (q11EdgeS001G024082P01LogY ^ 2)) = N3.frac (61390711483472245081) (310907763850207301431641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (310907763850207301431641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (310907763850207301431641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (61390711483472245081 : Int) * 310907763850207301431641 = (61390711483472245081 : Int) * 310907763850207301431641 := rfl
  have hBridge19 : (q11EdgeS001G024082P01LogP0 * (q11EdgeS001G024082P01LogY ^ 2)) = q11EdgeS001G024082P01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G024082P01LogY ^ 2) 0 q11EdgeS001G024082P01LogP0 q11EdgeS001G024082P01LogP1 q11EdgeS001G024082P01LogP0_exact hBridge19
theorem q11EdgeS001G024082P01LogP2_exact : (q11EdgeS001G024082P01LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G024082P01LogP2 := by
  have hBridge1 : q11EdgeS001G024082P01LogP2 = N3.frac (3768819456446930982323096945662528696561) (96663637622336270071608856865839260408195952881) := rfl
  have hBridge2 : q11EdgeS001G024082P01LogP1 = N3.frac (61390711483472245081) (310907763850207301431641) := rfl
  have hBridge3 : q11EdgeS001G024082P01LogY = N3.frac (7835222491) (557591036379) := rfl
  have hInt4 : (557591036379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (557591036379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (310907763850207301431641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (7835222491 : Int) * (7835222491 : Int) * (310907763850207301431641 : Int) = (61390711483472245081 : Int) * 557591036379 * 557591036379 := rfl
  have hBridge8 : (q11EdgeS001G024082P01LogY * q11EdgeS001G024082P01LogY) = N3.frac (61390711483472245081) (310907763850207301431641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G024082P01LogY ^ 2) = (q11EdgeS001G024082P01LogY * q11EdgeS001G024082P01LogY) := pow_two q11EdgeS001G024082P01LogY
  have hBridge10 : (q11EdgeS001G024082P01LogY ^ 2) = N3.frac (61390711483472245081) (310907763850207301431641) := hBridge9.trans hBridge8
  have hInt11 : (310907763850207301431641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (310907763850207301431641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (96663637622336270071608856865839260408195952881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (61390711483472245081 : Int) * (61390711483472245081 : Int) * (96663637622336270071608856865839260408195952881 : Int) = (3768819456446930982323096945662528696561 : Int) * 310907763850207301431641 * 310907763850207301431641 := rfl
  have hBridge15 : (q11EdgeS001G024082P01LogP1 * (q11EdgeS001G024082P01LogY ^ 2)) = N3.frac (3768819456446930982323096945662528696561) (96663637622336270071608856865839260408195952881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (96663637622336270071608856865839260408195952881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (96663637622336270071608856865839260408195952881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3768819456446930982323096945662528696561 : Int) * 96663637622336270071608856865839260408195952881 = (3768819456446930982323096945662528696561 : Int) * 96663637622336270071608856865839260408195952881 := rfl
  have hBridge19 : (q11EdgeS001G024082P01LogP1 * (q11EdgeS001G024082P01LogY ^ 2)) = q11EdgeS001G024082P01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G024082P01LogY ^ 2) 1 q11EdgeS001G024082P01LogP1 q11EdgeS001G024082P01LogP2 q11EdgeS001G024082P01LogP1_exact hBridge19
theorem q11EdgeS001G024082P01LogP3_exact : (q11EdgeS001G024082P01LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G024082P01LogP3 := by
  have hBridge1 : q11EdgeS001G024082P01LogP3 = N3.frac (231370507884030230686095174572155407980059658772935273866441) (30053475418787339051180326198077768444666505853801278782932293478507721) := rfl
  have hBridge2 : q11EdgeS001G024082P01LogP2 = N3.frac (3768819456446930982323096945662528696561) (96663637622336270071608856865839260408195952881) := rfl
  have hBridge3 : q11EdgeS001G024082P01LogY = N3.frac (7835222491) (557591036379) := rfl
  have hInt4 : (557591036379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (557591036379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (310907763850207301431641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (7835222491 : Int) * (7835222491 : Int) * (310907763850207301431641 : Int) = (61390711483472245081 : Int) * 557591036379 * 557591036379 := rfl
  have hBridge8 : (q11EdgeS001G024082P01LogY * q11EdgeS001G024082P01LogY) = N3.frac (61390711483472245081) (310907763850207301431641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G024082P01LogY ^ 2) = (q11EdgeS001G024082P01LogY * q11EdgeS001G024082P01LogY) := pow_two q11EdgeS001G024082P01LogY
  have hBridge10 : (q11EdgeS001G024082P01LogY ^ 2) = N3.frac (61390711483472245081) (310907763850207301431641) := hBridge9.trans hBridge8
  have hInt11 : (96663637622336270071608856865839260408195952881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (310907763850207301431641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (30053475418787339051180326198077768444666505853801278782932293478507721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3768819456446930982323096945662528696561 : Int) * (61390711483472245081 : Int) * (30053475418787339051180326198077768444666505853801278782932293478507721 : Int) = (231370507884030230686095174572155407980059658772935273866441 : Int) * 96663637622336270071608856865839260408195952881 * 310907763850207301431641 := rfl
  have hBridge15 : (q11EdgeS001G024082P01LogP2 * (q11EdgeS001G024082P01LogY ^ 2)) = N3.frac (231370507884030230686095174572155407980059658772935273866441) (30053475418787339051180326198077768444666505853801278782932293478507721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (30053475418787339051180326198077768444666505853801278782932293478507721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (30053475418787339051180326198077768444666505853801278782932293478507721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (231370507884030230686095174572155407980059658772935273866441 : Int) * 30053475418787339051180326198077768444666505853801278782932293478507721 = (231370507884030230686095174572155407980059658772935273866441 : Int) * 30053475418787339051180326198077768444666505853801278782932293478507721 := rfl
  have hBridge19 : (q11EdgeS001G024082P01LogP2 * (q11EdgeS001G024082P01LogY ^ 2)) = q11EdgeS001G024082P01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G024082P01LogY ^ 2) 2 q11EdgeS001G024082P01LogP2 q11EdgeS001G024082P01LogP3 q11EdgeS001G024082P01LogP2_exact hBridge19
theorem q11EdgeS001G024082P01LogP4_exact : (q11EdgeS001G024082P01LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G024082P01LogP4 := by
  have hBridge1 : q11EdgeS001G024082P01LogP4 = N3.frac (14204000095292940299536706996934514318031534999842830526910326486056817613226721) (9343858838382343991574358138771365703721070693939124469226223023488391993583752068427572200161) := rfl
  have hBridge2 : q11EdgeS001G024082P01LogP3 = N3.frac (231370507884030230686095174572155407980059658772935273866441) (30053475418787339051180326198077768444666505853801278782932293478507721) := rfl
  have hBridge3 : q11EdgeS001G024082P01LogY = N3.frac (7835222491) (557591036379) := rfl
  have hInt4 : (557591036379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (557591036379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (310907763850207301431641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (7835222491 : Int) * (7835222491 : Int) * (310907763850207301431641 : Int) = (61390711483472245081 : Int) * 557591036379 * 557591036379 := rfl
  have hBridge8 : (q11EdgeS001G024082P01LogY * q11EdgeS001G024082P01LogY) = N3.frac (61390711483472245081) (310907763850207301431641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G024082P01LogY ^ 2) = (q11EdgeS001G024082P01LogY * q11EdgeS001G024082P01LogY) := pow_two q11EdgeS001G024082P01LogY
  have hBridge10 : (q11EdgeS001G024082P01LogY ^ 2) = N3.frac (61390711483472245081) (310907763850207301431641) := hBridge9.trans hBridge8
  have hInt11 : (30053475418787339051180326198077768444666505853801278782932293478507721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (310907763850207301431641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (9343858838382343991574358138771365703721070693939124469226223023488391993583752068427572200161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (231370507884030230686095174572155407980059658772935273866441 : Int) * (61390711483472245081 : Int) * (9343858838382343991574358138771365703721070693939124469226223023488391993583752068427572200161 : Int) = (14204000095292940299536706996934514318031534999842830526910326486056817613226721 : Int) * 30053475418787339051180326198077768444666505853801278782932293478507721 * 310907763850207301431641 := rfl
  have hBridge15 : (q11EdgeS001G024082P01LogP3 * (q11EdgeS001G024082P01LogY ^ 2)) = N3.frac (14204000095292940299536706996934514318031534999842830526910326486056817613226721) (9343858838382343991574358138771365703721070693939124469226223023488391993583752068427572200161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (9343858838382343991574358138771365703721070693939124469226223023488391993583752068427572200161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (9343858838382343991574358138771365703721070693939124469226223023488391993583752068427572200161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (14204000095292940299536706996934514318031534999842830526910326486056817613226721 : Int) * 9343858838382343991574358138771365703721070693939124469226223023488391993583752068427572200161 = (14204000095292940299536706996934514318031534999842830526910326486056817613226721 : Int) * 9343858838382343991574358138771365703721070693939124469226223023488391993583752068427572200161 := rfl
  have hBridge19 : (q11EdgeS001G024082P01LogP3 * (q11EdgeS001G024082P01LogY ^ 2)) = q11EdgeS001G024082P01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G024082P01LogY ^ 2) 3 q11EdgeS001G024082P01LogP3 q11EdgeS001G024082P01LogP4 q11EdgeS001G024082P01LogP3_exact hBridge19
theorem q11EdgeS001G024082P01LogP5_exact : (q11EdgeS001G024082P01LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G024082P01LogP5 := by
  have hBridge1 : q11EdgeS001G024082P01LogP5 = N3.frac (871993671761341173471127200127197010401247076136782121230171833208297352249898660781497722530009401) (2905078257173450117056115001074443996238172677839539082149734089858334671437636202517843572326502550692661267510694201) := rfl
  have hBridge2 : q11EdgeS001G024082P01LogP4 = N3.frac (14204000095292940299536706996934514318031534999842830526910326486056817613226721) (9343858838382343991574358138771365703721070693939124469226223023488391993583752068427572200161) := rfl
  have hBridge3 : q11EdgeS001G024082P01LogY = N3.frac (7835222491) (557591036379) := rfl
  have hInt4 : (557591036379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (557591036379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (310907763850207301431641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (7835222491 : Int) * (7835222491 : Int) * (310907763850207301431641 : Int) = (61390711483472245081 : Int) * 557591036379 * 557591036379 := rfl
  have hBridge8 : (q11EdgeS001G024082P01LogY * q11EdgeS001G024082P01LogY) = N3.frac (61390711483472245081) (310907763850207301431641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G024082P01LogY ^ 2) = (q11EdgeS001G024082P01LogY * q11EdgeS001G024082P01LogY) := pow_two q11EdgeS001G024082P01LogY
  have hBridge10 : (q11EdgeS001G024082P01LogY ^ 2) = N3.frac (61390711483472245081) (310907763850207301431641) := hBridge9.trans hBridge8
  have hInt11 : (9343858838382343991574358138771365703721070693939124469226223023488391993583752068427572200161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (310907763850207301431641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2905078257173450117056115001074443996238172677839539082149734089858334671437636202517843572326502550692661267510694201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14204000095292940299536706996934514318031534999842830526910326486056817613226721 : Int) * (61390711483472245081 : Int) * (2905078257173450117056115001074443996238172677839539082149734089858334671437636202517843572326502550692661267510694201 : Int) = (871993671761341173471127200127197010401247076136782121230171833208297352249898660781497722530009401 : Int) * 9343858838382343991574358138771365703721070693939124469226223023488391993583752068427572200161 * 310907763850207301431641 := rfl
  have hBridge15 : (q11EdgeS001G024082P01LogP4 * (q11EdgeS001G024082P01LogY ^ 2)) = N3.frac (871993671761341173471127200127197010401247076136782121230171833208297352249898660781497722530009401) (2905078257173450117056115001074443996238172677839539082149734089858334671437636202517843572326502550692661267510694201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2905078257173450117056115001074443996238172677839539082149734089858334671437636202517843572326502550692661267510694201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2905078257173450117056115001074443996238172677839539082149734089858334671437636202517843572326502550692661267510694201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (871993671761341173471127200127197010401247076136782121230171833208297352249898660781497722530009401 : Int) * 2905078257173450117056115001074443996238172677839539082149734089858334671437636202517843572326502550692661267510694201 = (871993671761341173471127200127197010401247076136782121230171833208297352249898660781497722530009401 : Int) * 2905078257173450117056115001074443996238172677839539082149734089858334671437636202517843572326502550692661267510694201 := rfl
  have hBridge19 : (q11EdgeS001G024082P01LogP4 * (q11EdgeS001G024082P01LogY ^ 2)) = q11EdgeS001G024082P01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G024082P01LogY ^ 2) 4 q11EdgeS001G024082P01LogP4 q11EdgeS001G024082P01LogP5 q11EdgeS001G024082P01LogP4_exact hBridge19
theorem q11EdgeS001G024082P01LogP6_exact : (q11EdgeS001G024082P01LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G024082P01LogP6 := by
  have hBridge1 : q11EdgeS001G024082P01LogP6 = N3.frac (53532311918514095135847045548936860082828480676990420216445435886923475310663720473010352913763945861346151497506006481) (903211384747654824365178657339816761924524347770895795560385183876575006966355031370893614132559529708567956995101616851019670438145056613841) := rfl
  have hBridge2 : q11EdgeS001G024082P01LogP5 = N3.frac (871993671761341173471127200127197010401247076136782121230171833208297352249898660781497722530009401) (2905078257173450117056115001074443996238172677839539082149734089858334671437636202517843572326502550692661267510694201) := rfl
  have hBridge3 : q11EdgeS001G024082P01LogY = N3.frac (7835222491) (557591036379) := rfl
  have hInt4 : (557591036379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (557591036379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (310907763850207301431641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (7835222491 : Int) * (7835222491 : Int) * (310907763850207301431641 : Int) = (61390711483472245081 : Int) * 557591036379 * 557591036379 := rfl
  have hBridge8 : (q11EdgeS001G024082P01LogY * q11EdgeS001G024082P01LogY) = N3.frac (61390711483472245081) (310907763850207301431641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G024082P01LogY ^ 2) = (q11EdgeS001G024082P01LogY * q11EdgeS001G024082P01LogY) := pow_two q11EdgeS001G024082P01LogY
  have hBridge10 : (q11EdgeS001G024082P01LogY ^ 2) = N3.frac (61390711483472245081) (310907763850207301431641) := hBridge9.trans hBridge8
  have hInt11 : (2905078257173450117056115001074443996238172677839539082149734089858334671437636202517843572326502550692661267510694201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (310907763850207301431641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (903211384747654824365178657339816761924524347770895795560385183876575006966355031370893614132559529708567956995101616851019670438145056613841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (871993671761341173471127200127197010401247076136782121230171833208297352249898660781497722530009401 : Int) * (61390711483472245081 : Int) * (903211384747654824365178657339816761924524347770895795560385183876575006966355031370893614132559529708567956995101616851019670438145056613841 : Int) = (53532311918514095135847045548936860082828480676990420216445435886923475310663720473010352913763945861346151497506006481 : Int) * 2905078257173450117056115001074443996238172677839539082149734089858334671437636202517843572326502550692661267510694201 * 310907763850207301431641 := rfl
  have hBridge15 : (q11EdgeS001G024082P01LogP5 * (q11EdgeS001G024082P01LogY ^ 2)) = N3.frac (53532311918514095135847045548936860082828480676990420216445435886923475310663720473010352913763945861346151497506006481) (903211384747654824365178657339816761924524347770895795560385183876575006966355031370893614132559529708567956995101616851019670438145056613841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (903211384747654824365178657339816761924524347770895795560385183876575006966355031370893614132559529708567956995101616851019670438145056613841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (903211384747654824365178657339816761924524347770895795560385183876575006966355031370893614132559529708567956995101616851019670438145056613841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (53532311918514095135847045548936860082828480676990420216445435886923475310663720473010352913763945861346151497506006481 : Int) * 903211384747654824365178657339816761924524347770895795560385183876575006966355031370893614132559529708567956995101616851019670438145056613841 = (53532311918514095135847045548936860082828480676990420216445435886923475310663720473010352913763945861346151497506006481 : Int) * 903211384747654824365178657339816761924524347770895795560385183876575006966355031370893614132559529708567956995101616851019670438145056613841 := rfl
  have hBridge19 : (q11EdgeS001G024082P01LogP5 * (q11EdgeS001G024082P01LogY ^ 2)) = q11EdgeS001G024082P01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G024082P01LogY ^ 2) 5 q11EdgeS001G024082P01LogP5 q11EdgeS001G024082P01LogP6 q11EdgeS001G024082P01LogP5_exact hBridge19
def q11EdgeS001G024082P01LogPositive : QI := ⟨((1555149294051 : Rat) / 1099511627776), ((1555149294053 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G024082P01LogPositive_exact : logPos q11EdgeS001G024082P01LogArgument q11EdgeS001G024082P01LogK = q11EdgeS001G024082P01LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G024082P01LogArgument q11EdgeS001G024082P01LogK q11EdgeS001G024082P01LogDown q11EdgeS001G024082P01LogUp q11EdgeS001G024082P01LogY q11EdgeS001G024082P01LogH0 q11EdgeS001G024082P01LogP6 q11EdgeS001G024082P01LogPositive
    q11EdgeS001G024082P01LogDown_exact q11EdgeS001G024082P01LogUp_exact q11EdgeS001G024082P01LogY_exact q11EdgeS001G024082P01LogH0_exact q11EdgeS001G024082P01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G024082P01LogDown = N3.frac (282713129435) (274877906944) := rfl
  have hBridge5 : q11EdgeS001G024082P01LogUp = N3.frac (1130852517741) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G024082P01LogY = N3.frac (7835222491) (557591036379) := rfl
  have hBridge7 : q11EdgeS001G024082P01LogH0 = N3.frac (372842917696467167976083753965183257696177582268767749618364289972651813491634715565001736947411582627016842696588593124) (372818376337259431688868091804553646183898826989407515542549208198486282834496645989789925115234494005558195997205755795) := rfl
  have hBridge8 : q11EdgeS001G024082P01LogP6 = N3.frac (53532311918514095135847045548936860082828480676990420216445435886923475310663720473010352913763945861346151497506006481) (903211384747654824365178657339816761924524347770895795560385183876575006966355031370893614132559529708567956995101616851019670438145056613841) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (282713129435 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 282713129434 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G024082P01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (557591036379 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 557591036378 rfl
  have hInt15 : (0 : Int) * 557591036379 ≤ (7835222491 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7835222491 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS001G024082P01LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (557591036379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (372818376337259431688868091804553646183898826989407515542549208198486282834496645989789925115234494005558195997205755795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (207880184843028536547988513586725183887183425363906153046541563470999809984702302570246438597496402514168857492479566761838035066305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (7835222491 : Int) * (372842917696467167976083753965183257696177582268767749618364289972651813491634715565001736947411582627016842696588593124 : Int) * (207880184843028536547988513586725183887183425363906153046541563470999809984702302570246438597496402514168857492479566761838035066305 : Int) = (2921307214345421465769286379167714291637739437322251878665264551424967263981593563751289381784424916433107230132120033819212751884 : Int) * 557591036379 * 372818376337259431688868091804553646183898826989407515542549208198486282834496645989789925115234494005558195997205755795 := rfl
  have hBridge21 : (q11EdgeS001G024082P01LogY * q11EdgeS001G024082P01LogH0) = N3.frac (2921307214345421465769286379167714291637739437322251878665264551424967263981593563751289381784424916433107230132120033819212751884) (207880184843028536547988513586725183887183425363906153046541563470999809984702302570246438597496402514168857492479566761838035066305) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (207880184843028536547988513586725183887183425363906153046541563470999809984702302570246438597496402514168857492479566761838035066305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (207880184843028536547988513586725183887183425363906153046541563470999809984702302570246438597496402514168857492479566761838035066305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (2921307214345421465769286379167714291637739437322251878665264551424967263981593563751289381784424916433107230132120033819212751884 : Int) * (207880184843028536547988513586725183887183425363906153046541563470999809984702302570246438597496402514168857492479566761838035066305 : Int) = (5842614428690842931538572758335428583275478874644503757330529102849934527963187127502578763568849832866214460264240067638425503768 : Int) * 1 * 207880184843028536547988513586725183887183425363906153046541563470999809984702302570246438597496402514168857492479566761838035066305 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS001G024082P01LogY * q11EdgeS001G024082P01LogH0)) = N3.frac (5842614428690842931538572758335428583275478874644503757330529102849934527963187127502578763568849832866214460264240067638425503768) (207880184843028536547988513586725183887183425363906153046541563470999809984702302570246438597496402514168857492479566761838035066305) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (557591036379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (903211384747654824365178657339816761924524347770895795560385183876575006966355031370893614132559529708567956995101616851019670438145056613841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (503622572090756566907539188305600143463451437650192805099728881754175938955299046726157627439526789258113246976849413166378628482520331131647231585921739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7835222491 : Int) * (53532311918514095135847045548936860082828480676990420216445435886923475310663720473010352913763945861346151497506006481 : Int) * (503622572090756566907539188305600143463451437650192805099728881754175938955299046726157627439526789258113246976849413166378628482520331131647231585921739 : Int) = (419437574339168997508902471620931527259897834695714246671434367335521346549995594787867875625770652077725733749552392387522964171 : Int) * 557591036379 * 903211384747654824365178657339816761924524347770895795560385183876575006966355031370893614132559529708567956995101616851019670438145056613841 := rfl
  have hBridge31 : (q11EdgeS001G024082P01LogY * q11EdgeS001G024082P01LogP6) = N3.frac (419437574339168997508902471620931527259897834695714246671434367335521346549995594787867875625770652077725733749552392387522964171) (503622572090756566907539188305600143463451437650192805099728881754175938955299046726157627439526789258113246976849413166378628482520331131647231585921739) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (557591036379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (557591036379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (310907763850207301431641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (7835222491 : Int) * (7835222491 : Int) * (310907763850207301431641 : Int) = (61390711483472245081 : Int) * 557591036379 * 557591036379 := rfl
  have hBridge36 : (q11EdgeS001G024082P01LogY * q11EdgeS001G024082P01LogY) = N3.frac (61390711483472245081) (310907763850207301431641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS001G024082P01LogY ^ 2) = (q11EdgeS001G024082P01LogY * q11EdgeS001G024082P01LogY) := pow_two q11EdgeS001G024082P01LogY
  have hBridge38 : (q11EdgeS001G024082P01LogY ^ 2) = N3.frac (61390711483472245081) (310907763850207301431641) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (310907763850207301431641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (310907763850207301431641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 310907763850207301431641 - (61390711483472245081 : Int) * 1) * (310907763850207301431641 : Int) = (310846373138723829186560 : Int) * 1 * 310907763850207301431641 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS001G024082P01LogY ^ 2)) = N3.frac (310846373138723829186560) (310907763850207301431641) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (503622572090756566907539188305600143463451437650192805099728881754175938955299046726157627439526789258113246976849413166378628482520331131647231585921739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (310907763850207301431641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (503523128617113741622402439412573171352603536112091469231506999858775385107586865604231760072255734587849897270110189258318085244685831473409888081674240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (310846373138723829186560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (419437574339168997508902471620931527259897834695714246671434367335521346549995594787867875625770652077725733749552392387522964171 : Int) * 310907763850207301431641 * (503523128617113741622402439412573171352603536112091469231506999858775385107586865604231760072255734587849897270110189258318085244685831473409888081674240 : Int) = (419437574339168997508902471620931527259897834695714246671434367335521346549995594787867875625770652077725733749552392387522964171 : Int) * 503622572090756566907539188305600143463451437650192805099728881754175938955299046726157627439526789258113246976849413166378628482520331131647231585921739 * (310846373138723829186560 : Int) := rfl
  have hBridge49 : ((q11EdgeS001G024082P01LogY * q11EdgeS001G024082P01LogP6) / ((1 : Rat) - (q11EdgeS001G024082P01LogY ^ 2))) = N3.frac (419437574339168997508902471620931527259897834695714246671434367335521346549995594787867875625770652077725733749552392387522964171) (503523128617113741622402439412573171352603536112091469231506999858775385107586865604231760072255734587849897270110189258318085244685831473409888081674240) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (503523128617113741622402439412573171352603536112091469231506999858775385107586865604231760072255734587849897270110189258318085244685831473409888081674240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (251761564308556870811201219706286585676301768056045734615753499929387692553793432802115880036127867293924948635055094629159042622342915736704944040837120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (419437574339168997508902471620931527259897834695714246671434367335521346549995594787867875625770652077725733749552392387522964171 : Int) * (251761564308556870811201219706286585676301768056045734615753499929387692553793432802115880036127867293924948635055094629159042622342915736704944040837120 : Int) = (419437574339168997508902471620931527259897834695714246671434367335521346549995594787867875625770652077725733749552392387522964171 : Int) * 1 * 503523128617113741622402439412573171352603536112091469231506999858775385107586865604231760072255734587849897270110189258318085244685831473409888081674240 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS001G024082P01LogY * q11EdgeS001G024082P01LogP6) / ((1 : Rat) - (q11EdgeS001G024082P01LogY ^ 2)))) = N3.frac (419437574339168997508902471620931527259897834695714246671434367335521346549995594787867875625770652077725733749552392387522964171) (251761564308556870811201219706286585676301768056045734615753499929387692553793432802115880036127867293924948635055094629159042622342915736704944040837120) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS001G024082P01LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS001G024082P01LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS001G024082P01LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS001G024082P01LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1130852517741 : Int) * 274877906944 - (282713129435 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge70 : (q11EdgeS001G024082P01LogUp - q11EdgeS001G024082P01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1130852517740 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (282713129435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 274877906944 * (1130852517740 : Int) = (1 : Int) * 1099511627776 * (282713129435 : Int) := rfl
  have hBridge76 : ((q11EdgeS001G024082P01LogUp - q11EdgeS001G024082P01LogDown) / q11EdgeS001G024082P01LogDown) = N3.frac (1) (1130852517740) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (207880184843028536547988513586725183887183425363906153046541563470999809984702302570246438597496402514168857492479566761838035066305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (251761564308556870811201219706286585676301768056045734615753499929387692553793432802115880036127867293924948635055094629159042622342915736704944040837120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1762330950159898095678408537944006099734112376392320142310274499505713847876554029614811160252895071057474640445385662404113298356400410156934608285859840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((5842614428690842931538572758335428583275478874644503757330529102849934527963187127502578763568849832866214460264240067638425503768 : Int) * 251761564308556870811201219706286585676301768056045734615753499929387692553793432802115880036127867293924948635055094629159042622342915736704944040837120 - (419437574339168997508902471620931527259897834695714246671434367335521346549995594787867875625770652077725733749552392387522964171 : Int) * 207880184843028536547988513586725183887183425363906153046541563470999809984702302570246438597496402514168857492479566761838035066305) * (1762330950159898095678408537944006099734112376392320142310274499505713847876554029614811160252895071057474640445385662404113298356400410156934608285859840 : Int) = (49531513767450695716090481792680157382042788262092553619661100196992654037064710022624374033565494493328028759940826499323381745551897694068984148022387 : Int) * 207880184843028536547988513586725183887183425363906153046541563470999809984702302570246438597496402514168857492479566761838035066305 * 251761564308556870811201219706286585676301768056045734615753499929387692553793432802115880036127867293924948635055094629159042622342915736704944040837120 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS001G024082P01LogY * q11EdgeS001G024082P01LogH0)) - ((2 : Rat) * ((q11EdgeS001G024082P01LogY * q11EdgeS001G024082P01LogP6) / ((1 : Rat) - (q11EdgeS001G024082P01LogY ^ 2))))) = N3.frac (49531513767450695716090481792680157382042788262092553619661100196992654037064710022624374033565494493328028759940826499323381745551897694068984148022387) (1762330950159898095678408537944006099734112376392320142310274499505713847876554029614811160252895071057474640445385662404113298356400410156934608285859840) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS001G024082P01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (1762330950159898095678408537944006099734112376392320142310274499505713847876554029614811160252895071057474640445385662404113298356400410156934608285859840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (168068976417531785552826741976166353200350988044006361228015375090190300738959696732979885125436312776324714703119817963038759074821511283582173184000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((49531513767450695716090481792680157382042788262092553619661100196992654037064710022624374033565494493328028759940826499323381745551897694068984148022387 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 1762330950159898095678408537944006099734112376392320142310274499505713847876554029614811160252895071057474640445385662404113298356400410156934608285859840) * (168068976417531785552826741976166353200350988044006361228015375090190300738959696732979885125436312776324714703119817963038759074821511283582173184000000000000000000000 : Int) = (237716767540090219716519174703595436845724338181807417514465879960106163483628563473730801298330053146340233203795484178986957827335405929537990276227957579824958819331 : Int) * 1762330950159898095678408537944006099734112376392320142310274499505713847876554029614811160252895071057474640445385662404113298356400410156934608285859840 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS001G024082P01LogY * q11EdgeS001G024082P01LogH0)) - ((2 : Rat) * ((q11EdgeS001G024082P01LogY * q11EdgeS001G024082P01LogP6) / ((1 : Rat) - (q11EdgeS001G024082P01LogY ^ 2))))) + ((q11EdgeS001G024082P01LogK : Rat) * L2.lo)) = N3.frac (237716767540090219716519174703595436845724338181807417514465879960106163483628563473730801298330053146340233203795484178986957827335405929537990276227957579824958819331) (168068976417531785552826741976166353200350988044006361228015375090190300738959696732979885125436312776324714703119817963038759074821511283582173184000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (207880184843028536547988513586725183887183425363906153046541563470999809984702302570246438597496402514168857492479566761838035066305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (251761564308556870811201219706286585676301768056045734615753499929387692553793432802115880036127867293924948635055094629159042622342915736704944040837120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1762330950159898095678408537944006099734112376392320142310274499505713847876554029614811160252895071057474640445385662404113298356400410156934608285859840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((5842614428690842931538572758335428583275478874644503757330529102849934527963187127502578763568849832866214460264240067638425503768 : Int) * 251761564308556870811201219706286585676301768056045734615753499929387692553793432802115880036127867293924948635055094629159042622342915736704944040837120 + (419437574339168997508902471620931527259897834695714246671434367335521346549995594787867875625770652077725733749552392387522964171 : Int) * 207880184843028536547988513586725183887183425363906153046541563470999809984702302570246438597496402514168857492479566761838035066305) * (1762330950159898095678408537944006099734112376392320142310274499505713847876554029614811160252895071057474640445385662404113298356400410156934608285859840 : Int) = (49531513767450695716096353918720905748007912896695246661042738766678394036518110103767071332417194431655058910199587288452469905824391427562409469520781 : Int) * 207880184843028536547988513586725183887183425363906153046541563470999809984702302570246438597496402514168857492479566761838035066305 * 251761564308556870811201219706286585676301768056045734615753499929387692553793432802115880036127867293924948635055094629159042622342915736704944040837120 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS001G024082P01LogY * q11EdgeS001G024082P01LogH0)) + ((2 : Rat) * ((q11EdgeS001G024082P01LogY * q11EdgeS001G024082P01LogP6) / ((1 : Rat) - (q11EdgeS001G024082P01LogY ^ 2))))) = N3.frac (49531513767450695716096353918720905748007912896695246661042738766678394036518110103767071332417194431655058910199587288452469905824391427562409469520781) (1762330950159898095678408537944006099734112376392320142310274499505713847876554029614811160252895071057474640445385662404113298356400410156934608285859840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (1762330950159898095678408537944006099734112376392320142310274499505713847876554029614811160252895071057474640445385662404113298356400410156934608285859840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1130852517740 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1762330950159898095678408537944006099734112376392320142310274499505713847876554029614811160252895071057474640445385662404113298356400410156934608285859840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((49531513767450695716096353918720905748007912896695246661042738766678394036518110103767071332417194431655058910199587288452469905824391427562409469520781 : Int) * 1130852517740 + (1 : Int) * 1762330950159898095678408537944006099734112376392320142310274499505713847876554029614811160252895071057474640445385662404113298356400410156934608285859840) * (1762330950159898095678408537944006099734112376392320142310274499505713847876554029614811160252895071057474640445385662404113298356400410156934608285859840 : Int) = (49531513769009104900772268027349300919682623572247314673536528717773201508831103433174799012129378047253695982972254784397577056702080995199380232973197 : Int) * 1762330950159898095678408537944006099734112376392320142310274499505713847876554029614811160252895071057474640445385662404113298356400410156934608285859840 * 1130852517740 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS001G024082P01LogY * q11EdgeS001G024082P01LogH0)) + ((2 : Rat) * ((q11EdgeS001G024082P01LogY * q11EdgeS001G024082P01LogP6) / ((1 : Rat) - (q11EdgeS001G024082P01LogY ^ 2))))) + ((q11EdgeS001G024082P01LogUp - q11EdgeS001G024082P01LogDown) / q11EdgeS001G024082P01LogDown)) = N3.frac (49531513769009104900772268027349300919682623572247314673536528717773201508831103433174799012129378047253695982972254784397577056702080995199380232973197) (1762330950159898095678408537944006099734112376392320142310274499505713847876554029614811160252895071057474640445385662404113298356400410156934608285859840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS001G024082P01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (1762330950159898095678408537944006099734112376392320142310274499505713847876554029614811160252895071057474640445385662404113298356400410156934608285859840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (168068976417531785552826741976166353200350988044006361228015375090190300738959696732979885125436312776324714703119817963038759074821511283582173184000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((49531513769009104900772268027349300919682623572247314673536528717773201508831103433174799012129378047253695982972254784397577056702080995199380232973197 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 1762330950159898095678408537944006099734112376392320142310274499505713847876554029614811160252895071057474640445385662404113298356400410156934608285859840) * (168068976417531785552826741976166353200350988044006361228015375090190300738959696732979885125436312776324714703119817963038759074821511283582173184000000000000000000000 : Int) = (237716767540238841198243575046058829077569874641352817490561427948384093529365538419711050004605706185619721723801398717102377653083940573277559242298477105382845821949 : Int) * 1762330950159898095678408537944006099734112376392320142310274499505713847876554029614811160252895071057474640445385662404113298356400410156934608285859840 * 250000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS001G024082P01LogY * q11EdgeS001G024082P01LogH0)) + ((2 : Rat) * ((q11EdgeS001G024082P01LogY * q11EdgeS001G024082P01LogP6) / ((1 : Rat) - (q11EdgeS001G024082P01LogY ^ 2))))) + ((q11EdgeS001G024082P01LogUp - q11EdgeS001G024082P01LogDown) / q11EdgeS001G024082P01LogDown)) + ((q11EdgeS001G024082P01LogK : Rat) * L2.hi)) = N3.frac (237716767540238841198243575046058829077569874641352817490561427948384093529365538419711050004605706185619721723801398717102377653083940573277559242298477105382845821949) (168068976417531785552826741976166353200350988044006361228015375090190300738959696732979885125436312776324714703119817963038759074821511283582173184000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (168068976417531785552826741976166353200350988044006361228015375090190300738959696732979885125436312776324714703119817963038759074821511283582173184000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1555149294051 : Int) * 168068976417531785552826741976166353200350988044006361228015375090190300738959696732979885125436312776324714703119817963038759074821511283582173184000000000000000000000 ≤ (237716767540090219716519174703595436845724338181807417514465879960106163483628563473730801298330053146340233203795484178986957827335405929537990276227957579824958819331 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 54873496075458503316908239143210438002547875579823686865129104214256545535570948750333527971328210123851398548649949448073360812290554701038587449217928594794905337856 rfl
  have hInt114 : (237716767540090219716519174703595436845724338181807417514465879960106163483628563473730801298330053146340233203795484178986957827335405929537990276227957579824958819331 : Int) * 1099511627776 < ((1555149294051 : Int)+1) * 168068976417531785552826741976166353200350988044006361228015375090190300738959696732979885125436312776324714703119817963038759074821511283582173184000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 113195480342073282235918502832955915197803112464182674362886270875933755203388747982646357154108102652473316154469868514965398262530956582543585734782071405205094662143 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS001G024082P01LogY * q11EdgeS001G024082P01LogH0)) - ((2 : Rat) * ((q11EdgeS001G024082P01LogY * q11EdgeS001G024082P01LogP6) / ((1 : Rat) - (q11EdgeS001G024082P01LogY ^ 2))))) + ((q11EdgeS001G024082P01LogK : Rat) * L2.lo))) = N3.frac (1555149294051) 1099511627776 := root129_rdn_cert (1555149294051 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (168068976417531785552826741976166353200350988044006361228015375090190300738959696732979885125436312776324714703119817963038759074821511283582173184000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1555149294053 : Int)-1) * 168068976417531785552826741976166353200350988044006361228015375090190300738959696732979885125436312776324714703119817963038759074821511283582173184000000000000000000000 < (237716767540238841198243575046058829077569874641352817490561427948384093529365538419711050004605706185619721723801398717102377653083940573277559242298477105382845821949 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50215566951203173723497743694283462036915588225624783135302760808185697201484174999815022621483986187934918796358579459428205522290765122266652217361501358385658855423 rfl
  have hInt118 : (237716767540238841198243575046058829077569874641352817490561427948384093529365538419711050004605706185619721723801398717102377653083940573277559242298477105382845821949 : Int) * 1099511627776 ≤ (1555149294053 : Int) * 168068976417531785552826741976166353200350988044006361228015375090190300738959696732979885125436312776324714703119817963038759074821511283582173184000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 117853409466328611829328998281882891163435399818381578092712614282004603537475521733164862503952326588389795906761238503610553552530746161315520966638498641614341144576 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS001G024082P01LogY * q11EdgeS001G024082P01LogH0)) + ((2 : Rat) * ((q11EdgeS001G024082P01LogY * q11EdgeS001G024082P01LogP6) / ((1 : Rat) - (q11EdgeS001G024082P01LogY ^ 2))))) + ((q11EdgeS001G024082P01LogUp - q11EdgeS001G024082P01LogDown) / q11EdgeS001G024082P01LogDown)) + ((q11EdgeS001G024082P01LogK : Rat) * L2.hi))) = N3.frac (1555149294053) 1099511627776 := root129_rup_cert (1555149294053 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS001G024082P01LogPositive.lo = N3.frac (1555149294051) (1099511627776) := rfl
  have hBridge121 : q11EdgeS001G024082P01LogPositive.hi = N3.frac (1555149294053) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1555149294051 : Int) * 1099511627776 = (1555149294051 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS001G024082P01LogY * q11EdgeS001G024082P01LogH0)) - ((2 : Rat) * ((q11EdgeS001G024082P01LogY * q11EdgeS001G024082P01LogP6) / ((1 : Rat) - (q11EdgeS001G024082P01LogY ^ 2))))) + ((q11EdgeS001G024082P01LogK : Rat) * L2.lo))) = q11EdgeS001G024082P01LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1555149294053 : Int) * 1099511627776 = (1555149294053 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS001G024082P01LogY * q11EdgeS001G024082P01LogH0)) + ((2 : Rat) * ((q11EdgeS001G024082P01LogY * q11EdgeS001G024082P01LogP6) / ((1 : Rat) - (q11EdgeS001G024082P01LogY ^ 2))))) + ((q11EdgeS001G024082P01LogUp - q11EdgeS001G024082P01LogDown) / q11EdgeS001G024082P01LogDown)) + ((q11EdgeS001G024082P01LogK : Rat) * L2.hi))) = q11EdgeS001G024082P01LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS001G024082P01LogValue : QI := ⟨((1555149294051 : Rat) / 1099511627776), ((1555149294053 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G024082P01LogValue_exact : logI q11EdgeS001G024082P01LogArgument = q11EdgeS001G024082P01LogValue := by
  refine q11LogI082_exact q11EdgeS001G024082P01LogArgument q11EdgeS001G024082P01LogK q11EdgeS001G024082P01LogPositive q11EdgeS001G024082P01LogValue q11EdgeS001G024082P01LogK_exact q11EdgeS001G024082P01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G024082P01LogArgument = N3.frac (1614926619526685437315591286422370444693729) (392542477537826306683243674996369006250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (392542477537826306683243674996369006250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 392542477537826306683243674996369006249999 rfl
  have hInt7 : (0 : Int) * 392542477537826306683243674996369006250000 < (1614926619526685437315591286422370444693729 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1614926619526685437315591286422370444693728 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G024082P01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G024082P01LogPositive.lo = N3.frac (1555149294051) (1099511627776) := rfl
  have hBridge10 : q11EdgeS001G024082P01LogPositive.hi = N3.frac (1555149294053) (1099511627776) := rfl
  have hBridge11 : q11EdgeS001G024082P01LogValue.lo = N3.frac (1555149294051) (1099511627776) := rfl
  have hBridge12 : q11EdgeS001G024082P01LogValue.hi = N3.frac (1555149294053) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1555149294051 : Int) * 1099511627776 = (1555149294051 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS001G024082P01LogPositive.lo = q11EdgeS001G024082P01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1555149294053 : Int) * 1099511627776 = (1555149294053 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS001G024082P01LogPositive.hi = q11EdgeS001G024082P01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G024082P01AtanMagnitude : Rat := ((1268820338897402304527 : Rat) / 70863016637500000000)
def q11EdgeS001G024082P01AtanReduced : Rat := ((70863016637500000000 : Rat) / 1268820338897402304527)
def q11EdgeS001G024082P01AtanRatio : Rat := ((70863016637500000000 : Rat) / 1268820338897402304527)
def q11EdgeS001G024082P01AtanDown : Rat := ((61407205089 : Rat) / 1099511627776)
def q11EdgeS001G024082P01AtanUp : Rat := ((30703602545 : Rat) / 549755813888)
def q11EdgeS001G024082P01AtanIndex : Nat := 0
theorem q11EdgeS001G024082P01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G024082P01AtanArgument = q11EdgeS001G024082P01AtanMagnitude := by
  have hBridge1 : q11EdgeS001G024082P01AtanArgument = N3.frac (1268820338897402304527) (70863016637500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (70863016637500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 70863016637499999999 rfl
  have hInt5 : (0 : Int) * 70863016637500000000 ≤ (1268820338897402304527 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1268820338897402304527 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G024082P01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G024082P01AtanMagnitude = N3.frac (1268820338897402304527) (70863016637500000000) := rfl
  have hInt8 : (70863016637500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (70863016637500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1268820338897402304527 : Int) * 70863016637500000000 = (1268820338897402304527 : Int) * 70863016637500000000 := rfl
  have hBridge11 : q11EdgeS001G024082P01AtanArgument = q11EdgeS001G024082P01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G024082P01AtanReduced_exact : q11AtanPArg082 q11EdgeS001G024082P01AtanMagnitude = q11EdgeS001G024082P01AtanReduced := by
  have hBridge1 : q11EdgeS001G024082P01AtanMagnitude = N3.frac (1268820338897402304527) (70863016637500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (70863016637500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 70863016637499999999 rfl
  have hInt5 : (1 : Int) * 70863016637500000000 < (1268820338897402304527 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1197957322259902304526 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G024082P01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (70863016637500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1268820338897402304527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1268820338897402304527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 70863016637500000000 * (1268820338897402304527 : Int) = (70863016637500000000 : Int) * 1 * (1268820338897402304527 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G024082P01AtanMagnitude) = N3.frac (70863016637500000000) (1268820338897402304527) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G024082P01AtanReduced = N3.frac (70863016637500000000) (1268820338897402304527) := rfl
  have hInt14 : (1268820338897402304527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1268820338897402304527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (70863016637500000000 : Int) * 1268820338897402304527 = (70863016637500000000 : Int) * 1268820338897402304527 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G024082P01AtanMagnitude) = q11EdgeS001G024082P01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G024082P01AtanIndex_exact : atIdx q11EdgeS001G024082P01AtanReduced = q11EdgeS001G024082P01AtanIndex := by
  have hBridge1 : q11EdgeS001G024082P01AtanReduced = N3.frac (70863016637500000000) (1268820338897402304527) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (1268820338897402304527 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1268820338897402304526 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (70863016637500000000 : Int) * 8 < (1 : Int) * 1268820338897402304527 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 701916205797402304526 rfl
  have hBridge13 : q11EdgeS001G024082P01AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G024082P01AtanIndex]
theorem q11EdgeS001G024082P01AtanRatio_exact : (q11EdgeS001G024082P01AtanReduced - (q11EdgeS001G024082P01AtanIndex : Rat) / 4) / (1 + q11EdgeS001G024082P01AtanReduced * ((q11EdgeS001G024082P01AtanIndex : Rat) / 4)) = q11EdgeS001G024082P01AtanRatio := by
  have hBridge1 : q11EdgeS001G024082P01AtanReduced = N3.frac (70863016637500000000) (1268820338897402304527) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G024082P01AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G024082P01AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G024082P01AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G024082P01AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (1268820338897402304527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1268820338897402304527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((70863016637500000000 : Int) * 1 - (0 : Int) * 1268820338897402304527) * (1268820338897402304527 : Int) = (70863016637500000000 : Int) * 1268820338897402304527 * 1 := rfl
  have hBridge16 : (q11EdgeS001G024082P01AtanReduced - ((q11EdgeS001G024082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (70863016637500000000) (1268820338897402304527) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (1268820338897402304527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (70863016637500000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1268820338897402304527 * 1 := rfl
  have hBridge22 : (q11EdgeS001G024082P01AtanReduced * ((q11EdgeS001G024082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G024082P01AtanReduced * ((q11EdgeS001G024082P01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1268820338897402304527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1268820338897402304527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (70863016637500000000 : Int) * 1 * (1268820338897402304527 : Int) = (70863016637500000000 : Int) * 1268820338897402304527 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G024082P01AtanReduced - ((q11EdgeS001G024082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G024082P01AtanReduced * ((q11EdgeS001G024082P01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (70863016637500000000) (1268820338897402304527) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G024082P01AtanRatio = N3.frac (70863016637500000000) (1268820338897402304527) := rfl
  have hInt35 : (1268820338897402304527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (1268820338897402304527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (70863016637500000000 : Int) * 1268820338897402304527 = (70863016637500000000 : Int) * 1268820338897402304527 := rfl
  have hBridge38 : ((q11EdgeS001G024082P01AtanReduced - ((q11EdgeS001G024082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G024082P01AtanReduced * ((q11EdgeS001G024082P01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G024082P01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G024082P01AtanDown_exact : rdn q11EdgeS001G024082P01AtanRatio = q11EdgeS001G024082P01AtanDown := by
  have hBridge1 : q11EdgeS001G024082P01AtanRatio = N3.frac (70863016637500000000) (1268820338897402304527) := rfl
  have hInt2 : 0 < (1268820338897402304527 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (61407205089 : Int) * 1268820338897402304527 ≤ (70863016637500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 448127679769277862097 rfl
  have hInt4 : (70863016637500000000 : Int) * 1099511627776 < ((61407205089 : Int)+1) * 1268820338897402304527 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 820692659128124442429 rfl
  have hBridge5 : (rdn q11EdgeS001G024082P01AtanRatio) = N3.frac (61407205089) 1099511627776 := root129_rdn_cert (61407205089 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G024082P01AtanDown = N3.frac (61407205089) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (61407205089 : Int) * 1099511627776 = (61407205089 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G024082P01AtanRatio) = q11EdgeS001G024082P01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G024082P01AtanUp_exact : rup q11EdgeS001G024082P01AtanRatio = q11EdgeS001G024082P01AtanUp := by
  have hBridge1 : q11EdgeS001G024082P01AtanRatio = N3.frac (70863016637500000000) (1268820338897402304527) := rfl
  have hInt2 : 0 < (1268820338897402304527 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((61407205090 : Int)-1) * 1268820338897402304527 < (70863016637500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 448127679769277862096 rfl
  have hInt4 : (70863016637500000000 : Int) * 1099511627776 ≤ (61407205090 : Int) * 1268820338897402304527 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 820692659128124442430 rfl
  have hBridge5 : (rup q11EdgeS001G024082P01AtanRatio) = N3.frac (61407205090) 1099511627776 := root129_rup_cert (61407205090 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G024082P01AtanUp = N3.frac (30703602545) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (61407205090 : Int) * 549755813888 = (30703602545 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G024082P01AtanRatio) = q11EdgeS001G024082P01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G024082P01AtanH0 : Rat := ((993134475543167288839938708696390221430907879788562416166236947502448907291375550349376349401685393596972947155726671043997 : Rat) / (385 * 2 ^ 400))
def q11EdgeS001G024082P01AtanH1 : Rat := ((820819390561104498807290976731057174830056608557478913205051808402008464240870268625578478407516009 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS001G024082P01AtanH2 : Rat := ((135744847188472749639199963869400736841953446052748990331885668061911042077 : Rat) / (385 * 2 ^ 240))
def q11EdgeS001G024082P01AtanH3 : Rat := ((16037615576674695179811340451426509906919531980935 : Rat) / (77 * 2 ^ 160))
def q11EdgeS001G024082P01AtanH4 : Rat := ((13264246412229338354286647 : Rat) / (99 * 2 ^ 80))
def q11EdgeS001G024082P01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G024082P01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G024082P01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G024082P01AtanP1 : Rat := ((3770844836842507497921 : Rat) / (1 * 2 ^ 80))
def q11EdgeS001G024082P01AtanP2 : Rat := ((14219270783541796992363186055965103819322241 : Rat) / (1 * 2 ^ 160))
def q11EdgeS001G024082P01AtanP3 : Rat := ((53618663817784101228916028146203249762218105390503658118936560961 : Rat) / (1 * 2 ^ 240))
def q11EdgeS001G024082P01AtanP4 : Rat := ((202187661615685349376947795201689001500749282550569896828539724347168886800580597262081 : Rat) / (1 * 2 ^ 320))
def q11EdgeS001G024082P01AtanP5 : Rat := ((762418299876767137197248286969063552998309212444102496361368305905021384315726210965889919353091646399633601 : Rat) / (1 * 2 ^ 400))
def q11EdgeS001G024082P01AtanP6 : Rat := ((2874961109604549929873104959725551173479995733245110709178739297497904611568517672180414817230011804092086074566896209229669243521 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS001G024082P01AtanH6_exact : hsum (-q11EdgeS001G024082P01AtanDown ^ 2) 6 0 = q11EdgeS001G024082P01AtanH6 := by
  have hBridge1 : q11EdgeS001G024082P01AtanDown = N3.frac (61407205089) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (61407205089 : Int) * (61407205089 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3770844836842507497921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G024082P01AtanDown * q11EdgeS001G024082P01AtanDown) = N3.frac (3770844836842507497921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G024082P01AtanDown ^ 2) = (q11EdgeS001G024082P01AtanDown * q11EdgeS001G024082P01AtanDown) := pow_two q11EdgeS001G024082P01AtanDown
  have hBridge8 : (q11EdgeS001G024082P01AtanDown ^ 2) = N3.frac (3770844836842507497921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G024082P01AtanDown ^ 2)) = N3.frac (-3770844836842507497921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3770844836842507497921) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G024082P01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G024082P01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G024082P01AtanH5_exact : hsum (-q11EdgeS001G024082P01AtanDown ^ 2) 5 1 = q11EdgeS001G024082P01AtanH5 := by
  have hBridge1 : q11EdgeS001G024082P01AtanDown = N3.frac (61407205089) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (61407205089 : Int) * (61407205089 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3770844836842507497921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G024082P01AtanDown * q11EdgeS001G024082P01AtanDown) = N3.frac (3770844836842507497921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G024082P01AtanDown ^ 2) = (q11EdgeS001G024082P01AtanDown * q11EdgeS001G024082P01AtanDown) := pow_two q11EdgeS001G024082P01AtanDown
  have hBridge8 : (q11EdgeS001G024082P01AtanDown ^ 2) = N3.frac (3770844836842507497921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G024082P01AtanDown ^ 2)) = N3.frac (-3770844836842507497921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3770844836842507497921) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G024082P01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G024082P01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-3770844836842507497921 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G024082P01AtanDown ^ 2)) * q11EdgeS001G024082P01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G024082P01AtanDown ^ 2)) * q11EdgeS001G024082P01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G024082P01AtanDown ^ 2)) * q11EdgeS001G024082P01AtanH6)) = q11EdgeS001G024082P01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G024082P01AtanDown ^ 2) 5 0 q11EdgeS001G024082P01AtanH6 q11EdgeS001G024082P01AtanH5 q11EdgeS001G024082P01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_b307f79c62391318 : q11EdgeS001G024082P01AtanH4 = N3.frac (13264246412229338354286647) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G024082P01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G024082P01AtanH4_exact : hsum (-q11EdgeS001G024082P01AtanDown ^ 2) 4 2 = q11EdgeS001G024082P01AtanH4 := by
  have hBridge1 : q11EdgeS001G024082P01AtanDown = N3.frac (61407205089) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (61407205089 : Int) * (61407205089 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3770844836842507497921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G024082P01AtanDown * q11EdgeS001G024082P01AtanDown) = N3.frac (3770844836842507497921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G024082P01AtanDown ^ 2) = (q11EdgeS001G024082P01AtanDown * q11EdgeS001G024082P01AtanDown) := pow_two q11EdgeS001G024082P01AtanDown
  have hBridge8 : (q11EdgeS001G024082P01AtanDown ^ 2) = N3.frac (3770844836842507497921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G024082P01AtanDown ^ 2)) = N3.frac (-3770844836842507497921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3770844836842507497921) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G024082P01AtanH4 = N3.frac (13264246412229338354286647) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_b307f79c62391318
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G024082P01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-3770844836842507497921 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-3770844836842507497921 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G024082P01AtanDown ^ 2)) * q11EdgeS001G024082P01AtanH5) = N3.frac (-3770844836842507497921) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-3770844836842507497921 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13264246412229338354286647 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G024082P01AtanDown ^ 2)) * q11EdgeS001G024082P01AtanH5)) = N3.frac (13264246412229338354286647) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13264246412229338354286647 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13264246412229338354286647 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G024082P01AtanDown ^ 2)) * q11EdgeS001G024082P01AtanH5)) = q11EdgeS001G024082P01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G024082P01AtanDown ^ 2) 4 1 q11EdgeS001G024082P01AtanH5 q11EdgeS001G024082P01AtanH4 q11EdgeS001G024082P01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_e7b97c2ba4c5187f : q11EdgeS001G024082P01AtanH3 = N3.frac (16037615576674695179811340451426509906919531980935) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G024082P01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G024082P01AtanH3_exact : hsum (-q11EdgeS001G024082P01AtanDown ^ 2) 3 3 = q11EdgeS001G024082P01AtanH3 := by
  have hBridge1 : q11EdgeS001G024082P01AtanDown = N3.frac (61407205089) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (61407205089 : Int) * (61407205089 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3770844836842507497921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G024082P01AtanDown * q11EdgeS001G024082P01AtanDown) = N3.frac (3770844836842507497921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G024082P01AtanDown ^ 2) = (q11EdgeS001G024082P01AtanDown * q11EdgeS001G024082P01AtanDown) := pow_two q11EdgeS001G024082P01AtanDown
  have hBridge8 : (q11EdgeS001G024082P01AtanDown ^ 2) = N3.frac (3770844836842507497921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G024082P01AtanDown ^ 2)) = N3.frac (-3770844836842507497921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3770844836842507497921) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G024082P01AtanH3 = N3.frac (16037615576674695179811340451426509906919531980935) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_e7b97c2ba4c5187f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G024082P01AtanH4 = N3.frac (13264246412229338354286647) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_b307f79c62391318
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-3770844836842507497921 : Int) * (13264246412229338354286647 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-5557490566462417204170386921800472756532284543 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G024082P01AtanDown ^ 2)) * q11EdgeS001G024082P01AtanH4) = N3.frac (-5557490566462417204170386921800472756532284543) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-5557490566462417204170386921800472756532284543 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16037615576674695179811340451426509906919531980935 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G024082P01AtanDown ^ 2)) * q11EdgeS001G024082P01AtanH4)) = N3.frac (16037615576674695179811340451426509906919531980935) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16037615576674695179811340451426509906919531980935 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16037615576674695179811340451426509906919531980935 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G024082P01AtanDown ^ 2)) * q11EdgeS001G024082P01AtanH4)) = q11EdgeS001G024082P01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G024082P01AtanDown ^ 2) 3 2 q11EdgeS001G024082P01AtanH4 q11EdgeS001G024082P01AtanH3 q11EdgeS001G024082P01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_f0eaa81bfad3c67c : q11EdgeS001G024082P01AtanH2 = N3.frac (135744847188472749639199963869400736841953446052748990331885668061911042077) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G024082P01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G024082P01AtanH2_exact : hsum (-q11EdgeS001G024082P01AtanDown ^ 2) 2 4 = q11EdgeS001G024082P01AtanH2 := by
  have hBridge1 : q11EdgeS001G024082P01AtanDown = N3.frac (61407205089) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (61407205089 : Int) * (61407205089 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3770844836842507497921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G024082P01AtanDown * q11EdgeS001G024082P01AtanDown) = N3.frac (3770844836842507497921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G024082P01AtanDown ^ 2) = (q11EdgeS001G024082P01AtanDown * q11EdgeS001G024082P01AtanDown) := pow_two q11EdgeS001G024082P01AtanDown
  have hBridge8 : (q11EdgeS001G024082P01AtanDown ^ 2) = N3.frac (3770844836842507497921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G024082P01AtanDown ^ 2)) = N3.frac (-3770844836842507497921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3770844836842507497921) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G024082P01AtanH2 = N3.frac (135744847188472749639199963869400736841953446052748990331885668061911042077) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_f0eaa81bfad3c67c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G024082P01AtanH3 = N3.frac (16037615576674695179811340451426509906919531980935) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_e7b97c2ba4c5187f
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-3770844836842507497921 : Int) * (16037615576674695179811340451426509906919531980935 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-60475359892568747742788737560797775352562801334733888695601887524136135 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G024082P01AtanDown ^ 2)) * q11EdgeS001G024082P01AtanH3) = N3.frac (-60475359892568747742788737560797775352562801334733888695601887524136135) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-60475359892568747742788737560797775352562801334733888695601887524136135 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (135744847188472749639199963869400736841953446052748990331885668061911042077 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G024082P01AtanDown ^ 2)) * q11EdgeS001G024082P01AtanH3)) = N3.frac (135744847188472749639199963869400736841953446052748990331885668061911042077) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (135744847188472749639199963869400736841953446052748990331885668061911042077 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (135744847188472749639199963869400736841953446052748990331885668061911042077 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G024082P01AtanDown ^ 2)) * q11EdgeS001G024082P01AtanH3)) = q11EdgeS001G024082P01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G024082P01AtanDown ^ 2) 2 3 q11EdgeS001G024082P01AtanH3 q11EdgeS001G024082P01AtanH2 q11EdgeS001G024082P01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_d5e5aa692029ead8 : q11EdgeS001G024082P01AtanH1 = N3.frac (820819390561104498807290976731057174830056608557478913205051808402008464240870268625578478407516009) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G024082P01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G024082P01AtanH1_exact : hsum (-q11EdgeS001G024082P01AtanDown ^ 2) 1 5 = q11EdgeS001G024082P01AtanH1 := by
  have hBridge1 : q11EdgeS001G024082P01AtanDown = N3.frac (61407205089) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (61407205089 : Int) * (61407205089 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3770844836842507497921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G024082P01AtanDown * q11EdgeS001G024082P01AtanDown) = N3.frac (3770844836842507497921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G024082P01AtanDown ^ 2) = (q11EdgeS001G024082P01AtanDown * q11EdgeS001G024082P01AtanDown) := pow_two q11EdgeS001G024082P01AtanDown
  have hBridge8 : (q11EdgeS001G024082P01AtanDown ^ 2) = N3.frac (3770844836842507497921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G024082P01AtanDown ^ 2)) = N3.frac (-3770844836842507497921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3770844836842507497921) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G024082P01AtanH1 = N3.frac (820819390561104498807290976731057174830056608557478913205051808402008464240870268625578478407516009) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_d5e5aa692029ead8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G024082P01AtanH2 = N3.frac (135744847188472749639199963869400736841953446052748990331885668061911042077) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_f0eaa81bfad3c67c
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-3770844836842507497921 : Int) * (135744847188472749639199963869400736841953446052748990331885668061911042077 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-511872756148627638264126714740129763994877516610801074853070203182043394892114377753975021021917 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G024082P01AtanDown ^ 2)) * q11EdgeS001G024082P01AtanH2) = N3.frac (-511872756148627638264126714740129763994877516610801074853070203182043394892114377753975021021917) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-511872756148627638264126714740129763994877516610801074853070203182043394892114377753975021021917 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (820819390561104498807290976731057174830056608557478913205051808402008464240870268625578478407516009 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G024082P01AtanDown ^ 2)) * q11EdgeS001G024082P01AtanH2)) = N3.frac (820819390561104498807290976731057174830056608557478913205051808402008464240870268625578478407516009) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (820819390561104498807290976731057174830056608557478913205051808402008464240870268625578478407516009 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (820819390561104498807290976731057174830056608557478913205051808402008464240870268625578478407516009 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G024082P01AtanDown ^ 2)) * q11EdgeS001G024082P01AtanH2)) = q11EdgeS001G024082P01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G024082P01AtanDown ^ 2) 1 4 q11EdgeS001G024082P01AtanH2 q11EdgeS001G024082P01AtanH1 q11EdgeS001G024082P01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_7abb89ca223f5acb : q11EdgeS001G024082P01AtanH0 = N3.frac (993134475543167288839938708696390221430907879788562416166236947502448907291375550349376349401685393596972947155726671043997) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G024082P01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G024082P01AtanH0_exact : hsum (-q11EdgeS001G024082P01AtanDown ^ 2) 0 6 = q11EdgeS001G024082P01AtanH0 := by
  have hBridge1 : q11EdgeS001G024082P01AtanDown = N3.frac (61407205089) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (61407205089 : Int) * (61407205089 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3770844836842507497921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G024082P01AtanDown * q11EdgeS001G024082P01AtanDown) = N3.frac (3770844836842507497921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G024082P01AtanDown ^ 2) = (q11EdgeS001G024082P01AtanDown * q11EdgeS001G024082P01AtanDown) := pow_two q11EdgeS001G024082P01AtanDown
  have hBridge8 : (q11EdgeS001G024082P01AtanDown ^ 2) = N3.frac (3770844836842507497921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G024082P01AtanDown ^ 2)) = N3.frac (-3770844836842507497921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3770844836842507497921) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G024082P01AtanH0 = N3.frac (993134475543167288839938708696390221430907879788562416166236947502448907291375550349376349401685393596972947155726671043997) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_7abb89ca223f5acb
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G024082P01AtanH1 = N3.frac (820819390561104498807290976731057174830056608557478913205051808402008464240870268625578478407516009) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_d5e5aa692029ead8
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-3770844836842507497921 : Int) * (820819390561104498807290976731057174830056608557478913205051808402008464240870268625578478407516009 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-1031727520292518177590172524769350186028850450688636273566904765700427185108309583037111611167671505849774053781113905763 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G024082P01AtanDown ^ 2)) * q11EdgeS001G024082P01AtanH1) = N3.frac (-1031727520292518177590172524769350186028850450688636273566904765700427185108309583037111611167671505849774053781113905763) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-1031727520292518177590172524769350186028850450688636273566904765700427185108309583037111611167671505849774053781113905763 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (993134475543167288839938708696390221430907879788562416166236947502448907291375550349376349401685393596972947155726671043997 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G024082P01AtanDown ^ 2)) * q11EdgeS001G024082P01AtanH1)) = N3.frac (993134475543167288839938708696390221430907879788562416166236947502448907291375550349376349401685393596972947155726671043997) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (993134475543167288839938708696390221430907879788562416166236947502448907291375550349376349401685393596972947155726671043997 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (993134475543167288839938708696390221430907879788562416166236947502448907291375550349376349401685393596972947155726671043997 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G024082P01AtanDown ^ 2)) * q11EdgeS001G024082P01AtanH1)) = q11EdgeS001G024082P01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G024082P01AtanDown ^ 2) 0 5 q11EdgeS001G024082P01AtanH1 q11EdgeS001G024082P01AtanH0 q11EdgeS001G024082P01AtanH1_exact hBridge33
theorem q11EdgeS001G024082P01AtanP0_exact : (q11EdgeS001G024082P01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G024082P01AtanP0 := by
  have hBridge1 : q11EdgeS001G024082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G024082P01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_f3ea6a17ebda4121 : q11EdgeS001G024082P01AtanP1 = N3.frac (3770844836842507497921) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G024082P01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G024082P01AtanP1_exact : (q11EdgeS001G024082P01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G024082P01AtanP1 := by
  have hBridge1 : q11EdgeS001G024082P01AtanP1 = N3.frac (3770844836842507497921) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_f3ea6a17ebda4121
  have hBridge2 : q11EdgeS001G024082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G024082P01AtanDown = N3.frac (61407205089) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (61407205089 : Int) * (61407205089 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3770844836842507497921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G024082P01AtanDown * q11EdgeS001G024082P01AtanDown) = N3.frac (3770844836842507497921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G024082P01AtanDown ^ 2) = (q11EdgeS001G024082P01AtanDown * q11EdgeS001G024082P01AtanDown) := pow_two q11EdgeS001G024082P01AtanDown
  have hBridge10 : (q11EdgeS001G024082P01AtanDown ^ 2) = N3.frac (3770844836842507497921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (3770844836842507497921 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3770844836842507497921 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G024082P01AtanP0 * (q11EdgeS001G024082P01AtanDown ^ 2)) = N3.frac (3770844836842507497921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3770844836842507497921 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (3770844836842507497921 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G024082P01AtanP0 * (q11EdgeS001G024082P01AtanDown ^ 2)) = q11EdgeS001G024082P01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G024082P01AtanDown ^ 2) 0 q11EdgeS001G024082P01AtanP0 q11EdgeS001G024082P01AtanP1 q11EdgeS001G024082P01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_5569a469490326db : q11EdgeS001G024082P01AtanP2 = N3.frac (14219270783541796992363186055965103819322241) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G024082P01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G024082P01AtanP2_exact : (q11EdgeS001G024082P01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G024082P01AtanP2 := by
  have hBridge1 : q11EdgeS001G024082P01AtanP2 = N3.frac (14219270783541796992363186055965103819322241) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_5569a469490326db
  have hBridge2 : q11EdgeS001G024082P01AtanP1 = N3.frac (3770844836842507497921) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_f3ea6a17ebda4121
  have hBridge3 : q11EdgeS001G024082P01AtanDown = N3.frac (61407205089) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (61407205089 : Int) * (61407205089 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3770844836842507497921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G024082P01AtanDown * q11EdgeS001G024082P01AtanDown) = N3.frac (3770844836842507497921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G024082P01AtanDown ^ 2) = (q11EdgeS001G024082P01AtanDown * q11EdgeS001G024082P01AtanDown) := pow_two q11EdgeS001G024082P01AtanDown
  have hBridge10 : (q11EdgeS001G024082P01AtanDown ^ 2) = N3.frac (3770844836842507497921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3770844836842507497921 : Int) * (3770844836842507497921 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (14219270783541796992363186055965103819322241 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G024082P01AtanP1 * (q11EdgeS001G024082P01AtanDown ^ 2)) = N3.frac (14219270783541796992363186055965103819322241) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (14219270783541796992363186055965103819322241 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (14219270783541796992363186055965103819322241 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G024082P01AtanP1 * (q11EdgeS001G024082P01AtanDown ^ 2)) = q11EdgeS001G024082P01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G024082P01AtanDown ^ 2) 1 q11EdgeS001G024082P01AtanP1 q11EdgeS001G024082P01AtanP2 q11EdgeS001G024082P01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_48565d847c097918 : q11EdgeS001G024082P01AtanP3 = N3.frac (53618663817784101228916028146203249762218105390503658118936560961) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G024082P01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G024082P01AtanP3_exact : (q11EdgeS001G024082P01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G024082P01AtanP3 := by
  have hBridge1 : q11EdgeS001G024082P01AtanP3 = N3.frac (53618663817784101228916028146203249762218105390503658118936560961) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_48565d847c097918
  have hBridge2 : q11EdgeS001G024082P01AtanP2 = N3.frac (14219270783541796992363186055965103819322241) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_5569a469490326db
  have hBridge3 : q11EdgeS001G024082P01AtanDown = N3.frac (61407205089) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (61407205089 : Int) * (61407205089 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3770844836842507497921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G024082P01AtanDown * q11EdgeS001G024082P01AtanDown) = N3.frac (3770844836842507497921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G024082P01AtanDown ^ 2) = (q11EdgeS001G024082P01AtanDown * q11EdgeS001G024082P01AtanDown) := pow_two q11EdgeS001G024082P01AtanDown
  have hBridge10 : (q11EdgeS001G024082P01AtanDown ^ 2) = N3.frac (3770844836842507497921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (14219270783541796992363186055965103819322241 : Int) * (3770844836842507497921 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (53618663817784101228916028146203249762218105390503658118936560961 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G024082P01AtanP2 * (q11EdgeS001G024082P01AtanDown ^ 2)) = N3.frac (53618663817784101228916028146203249762218105390503658118936560961) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (53618663817784101228916028146203249762218105390503658118936560961 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (53618663817784101228916028146203249762218105390503658118936560961 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G024082P01AtanP2 * (q11EdgeS001G024082P01AtanDown ^ 2)) = q11EdgeS001G024082P01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G024082P01AtanDown ^ 2) 2 q11EdgeS001G024082P01AtanP2 q11EdgeS001G024082P01AtanP3 q11EdgeS001G024082P01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_56df74cd7be28b08 : q11EdgeS001G024082P01AtanP4 = N3.frac (202187661615685349376947795201689001500749282550569896828539724347168886800580597262081) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G024082P01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G024082P01AtanP4_exact : (q11EdgeS001G024082P01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G024082P01AtanP4 := by
  have hBridge1 : q11EdgeS001G024082P01AtanP4 = N3.frac (202187661615685349376947795201689001500749282550569896828539724347168886800580597262081) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_56df74cd7be28b08
  have hBridge2 : q11EdgeS001G024082P01AtanP3 = N3.frac (53618663817784101228916028146203249762218105390503658118936560961) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_48565d847c097918
  have hBridge3 : q11EdgeS001G024082P01AtanDown = N3.frac (61407205089) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (61407205089 : Int) * (61407205089 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3770844836842507497921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G024082P01AtanDown * q11EdgeS001G024082P01AtanDown) = N3.frac (3770844836842507497921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G024082P01AtanDown ^ 2) = (q11EdgeS001G024082P01AtanDown * q11EdgeS001G024082P01AtanDown) := pow_two q11EdgeS001G024082P01AtanDown
  have hBridge10 : (q11EdgeS001G024082P01AtanDown ^ 2) = N3.frac (3770844836842507497921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (53618663817784101228916028146203249762218105390503658118936560961 : Int) * (3770844836842507497921 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (202187661615685349376947795201689001500749282550569896828539724347168886800580597262081 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G024082P01AtanP3 * (q11EdgeS001G024082P01AtanDown ^ 2)) = N3.frac (202187661615685349376947795201689001500749282550569896828539724347168886800580597262081) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (202187661615685349376947795201689001500749282550569896828539724347168886800580597262081 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (202187661615685349376947795201689001500749282550569896828539724347168886800580597262081 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G024082P01AtanP3 * (q11EdgeS001G024082P01AtanDown ^ 2)) = q11EdgeS001G024082P01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G024082P01AtanDown ^ 2) 3 q11EdgeS001G024082P01AtanP3 q11EdgeS001G024082P01AtanP4 q11EdgeS001G024082P01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_0a23e55f5bf0696e : q11EdgeS001G024082P01AtanP5 = N3.frac (762418299876767137197248286969063552998309212444102496361368305905021384315726210965889919353091646399633601) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G024082P01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G024082P01AtanP5_exact : (q11EdgeS001G024082P01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G024082P01AtanP5 := by
  have hBridge1 : q11EdgeS001G024082P01AtanP5 = N3.frac (762418299876767137197248286969063552998309212444102496361368305905021384315726210965889919353091646399633601) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_0a23e55f5bf0696e
  have hBridge2 : q11EdgeS001G024082P01AtanP4 = N3.frac (202187661615685349376947795201689001500749282550569896828539724347168886800580597262081) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_56df74cd7be28b08
  have hBridge3 : q11EdgeS001G024082P01AtanDown = N3.frac (61407205089) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (61407205089 : Int) * (61407205089 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3770844836842507497921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G024082P01AtanDown * q11EdgeS001G024082P01AtanDown) = N3.frac (3770844836842507497921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G024082P01AtanDown ^ 2) = (q11EdgeS001G024082P01AtanDown * q11EdgeS001G024082P01AtanDown) := pow_two q11EdgeS001G024082P01AtanDown
  have hBridge10 : (q11EdgeS001G024082P01AtanDown ^ 2) = N3.frac (3770844836842507497921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (202187661615685349376947795201689001500749282550569896828539724347168886800580597262081 : Int) * (3770844836842507497921 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (762418299876767137197248286969063552998309212444102496361368305905021384315726210965889919353091646399633601 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G024082P01AtanP4 * (q11EdgeS001G024082P01AtanDown ^ 2)) = N3.frac (762418299876767137197248286969063552998309212444102496361368305905021384315726210965889919353091646399633601) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (762418299876767137197248286969063552998309212444102496361368305905021384315726210965889919353091646399633601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (762418299876767137197248286969063552998309212444102496361368305905021384315726210965889919353091646399633601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G024082P01AtanP4 * (q11EdgeS001G024082P01AtanDown ^ 2)) = q11EdgeS001G024082P01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G024082P01AtanDown ^ 2) 4 q11EdgeS001G024082P01AtanP4 q11EdgeS001G024082P01AtanP5 q11EdgeS001G024082P01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_427ba0a264230ea3 : q11EdgeS001G024082P01AtanP6 = N3.frac (2874961109604549929873104959725551173479995733245110709178739297497904611568517672180414817230011804092086074566896209229669243521) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS001G024082P01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G024082P01AtanP6_exact : (q11EdgeS001G024082P01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G024082P01AtanP6 := by
  have hBridge1 : q11EdgeS001G024082P01AtanP6 = N3.frac (2874961109604549929873104959725551173479995733245110709178739297497904611568517672180414817230011804092086074566896209229669243521) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_427ba0a264230ea3
  have hBridge2 : q11EdgeS001G024082P01AtanP5 = N3.frac (762418299876767137197248286969063552998309212444102496361368305905021384315726210965889919353091646399633601) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_0a23e55f5bf0696e
  have hBridge3 : q11EdgeS001G024082P01AtanDown = N3.frac (61407205089) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (61407205089 : Int) * (61407205089 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3770844836842507497921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G024082P01AtanDown * q11EdgeS001G024082P01AtanDown) = N3.frac (3770844836842507497921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G024082P01AtanDown ^ 2) = (q11EdgeS001G024082P01AtanDown * q11EdgeS001G024082P01AtanDown) := pow_two q11EdgeS001G024082P01AtanDown
  have hBridge10 : (q11EdgeS001G024082P01AtanDown ^ 2) = N3.frac (3770844836842507497921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (762418299876767137197248286969063552998309212444102496361368305905021384315726210965889919353091646399633601 : Int) * (3770844836842507497921 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (2874961109604549929873104959725551173479995733245110709178739297497904611568517672180414817230011804092086074566896209229669243521 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G024082P01AtanP5 * (q11EdgeS001G024082P01AtanDown ^ 2)) = N3.frac (2874961109604549929873104959725551173479995733245110709178739297497904611568517672180414817230011804092086074566896209229669243521) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2874961109604549929873104959725551173479995733245110709178739297497904611568517672180414817230011804092086074566896209229669243521 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (2874961109604549929873104959725551173479995733245110709178739297497904611568517672180414817230011804092086074566896209229669243521 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G024082P01AtanP5 * (q11EdgeS001G024082P01AtanDown ^ 2)) = q11EdgeS001G024082P01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G024082P01AtanDown ^ 2) 5 q11EdgeS001G024082P01AtanP5 q11EdgeS001G024082P01AtanP6 q11EdgeS001G024082P01AtanP5_exact hBridge19
def q11EdgeS001G024082P01AtanSeries : QI := ⟨((958452059244122973831636807763782929616997550423718038896069246172521456894614644233434264627327632408790929134947245655801894368635975230335371020588290379039 : Rat) / (5005 * 2 ^ 520)), ((958452059259747461264329738778763851821021833243294441457158616057707132765330305722789224923101701358397624318697199071751182049391317512684743096285511054049 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS001G024082P01AtanShifted : QI := ⟨((958452059244122973831636807763782929616997550423718038896069246172521456894614644233434264627327632408790929134947245655801894368635975230335371020588290379039 : Rat) / (5005 * 2 ^ 520)), ((958452059259747461264329738778763851821021833243294441457158616057707132765330305722789224923101701358397624318697199071751182049391317512684743096285511054049 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS001G024082P01AtanPositive : QI := ⟨((496416155050668108488833931542114694081080061433209712241539350859771935899047437136654563221074539783264494527407695498142760509606506684879366048592274638738732723512749923 : Rat) / (95462799072265625 * 2 ^ 520)), ((496416155050966121937903693042232285486237824276686624457576589535427849915881007340863205596601678308307795588800029549944493674909570011114924767283979869083787970418888861 : Rat) / (95462799072265625 * 2 ^ 520))⟩
def q11EdgeS001G024082P01AtanValue : QI := ⟨((416441337091 : Rat) / 274877906944), ((832882674183 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_12ef13814f00ef6c : q11EdgeS001G024082P01AtanSeries.lo = N3.frac (958452059244122973831636807763782929616997550423718038896069246172521456894614644233434264627327632408790929134947245655801894368635975230335371020588290379039) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G024082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_0f7262689e08f624 : q11EdgeS001G024082P01AtanSeries.hi = N3.frac (958452059259747461264329738778763851821021833243294441457158616057707132765330305722789224923101701358397624318697199071751182049391317512684743096285511054049) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G024082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G024082P01AtanSeries_exact : atser q11EdgeS001G024082P01AtanRatio = q11EdgeS001G024082P01AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G024082P01AtanRatio q11EdgeS001G024082P01AtanDown q11EdgeS001G024082P01AtanUp q11EdgeS001G024082P01AtanH0 q11EdgeS001G024082P01AtanP6 q11EdgeS001G024082P01AtanSeries
    q11EdgeS001G024082P01AtanDown_exact q11EdgeS001G024082P01AtanUp_exact q11EdgeS001G024082P01AtanH0_exact q11EdgeS001G024082P01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G024082P01AtanDown = N3.frac (61407205089) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G024082P01AtanUp = N3.frac (30703602545) (549755813888) := rfl
  have hBridge6 : q11EdgeS001G024082P01AtanH0 = N3.frac (993134475543167288839938708696390221430907879788562416166236947502448907291375550349376349401685393596972947155726671043997) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_7abb89ca223f5acb
  have hBridge7 : q11EdgeS001G024082P01AtanP6 = N3.frac (2874961109604549929873104959725551173479995733245110709178739297497904611568517672180414817230011804092086074566896209229669243521) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_427ba0a264230ea3
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (61407205089 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 61407205089 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G024082P01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (61407205089 : Int) * (993134475543167288839938708696390221430907879788562416166236947502448907291375550349376349401685393596972947155726671043997 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (60985612420635728378430217179109062161381883217642410245997481352652206379785445901224399090955417406865005175576466909625961521300733 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G024082P01AtanDown * q11EdgeS001G024082P01AtanH0) = N3.frac (60985612420635728378430217179109062161381883217642410245997481352652206379785445901224399090955417406865005175576466909625961521300733) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (61407205089 : Int) * (2874961109604549929873104959725551173479995733245110709178739297497904611568517672180414817230011804092086074566896209229669243521 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (176543326480385605231258324007090006063450715830227448825049078799917613030346846671303602490737785739773619022770342370342953940529531478369 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G024082P01AtanDown * q11EdgeS001G024082P01AtanP6) = N3.frac (176543326480385605231258324007090006063450715830227448825049078799917613030346846671303602490737785739773619022770342370342953940529531478369) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (176543326480385605231258324007090006063450715830227448825049078799917613030346846671303602490737785739773619022770342370342953940529531478369 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (176543326480385605231258324007090006063450715830227448825049078799917613030346846671303602490737785739773619022770342370342953940529531478369 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G024082P01AtanDown * q11EdgeS001G024082P01AtanP6) / (13 : Rat)) = N3.frac (176543326480385605231258324007090006063450715830227448825049078799917613030346846671303602490737785739773619022770342370342953940529531478369) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((60985612420635728378430217179109062161381883217642410245997481352652206379785445901224399090955417406865005175576466909625961521300733 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (176543326480385605231258324007090006063450715830227448825049078799917613030346846671303602490737785739773619022770342370342953940529531478369 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (958452059244122973831636807763782929616997550423718038896069246172521456894614644233434264627327632408790929134947245655801894368635975230335371020588290379039 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G024082P01AtanDown * q11EdgeS001G024082P01AtanH0) - ((q11EdgeS001G024082P01AtanDown * q11EdgeS001G024082P01AtanP6) / (13 : Rat))) = N3.frac (958452059244122973831636807763782929616997550423718038896069246172521456894614644233434264627327632408790929134947245655801894368635975230335371020588290379039) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((60985612420635728378430217179109062161381883217642410245997481352652206379785445901224399090955417406865005175576466909625961521300733 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (176543326480385605231258324007090006063450715830227448825049078799917613030346846671303602490737785739773619022770342370342953940529531478369 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (958452059244123109769998197660698957685907035883022707753120435447657052182405320169996297994399569312564847003042265281488541901799600394409905228327528723169 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G024082P01AtanDown * q11EdgeS001G024082P01AtanH0) + ((q11EdgeS001G024082P01AtanDown * q11EdgeS001G024082P01AtanP6) / (13 : Rat))) = N3.frac (958452059244123109769998197660698957685907035883022707753120435447657052182405320169996297994399569312564847003042265281488541901799600394409905228327528723169) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((30703602545 : Int) * 1099511627776 - (61407205089 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS001G024082P01AtanUp - q11EdgeS001G024082P01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((958452059244123109769998197660698957685907035883022707753120435447657052182405320169996297994399569312564847003042265281488541901799600394409905228327528723169 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (958452059259747461264329738778763851821021833243294441457158616057707132765330305722789224923101701358397624318697199071751182049391317512684743096285511054049 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G024082P01AtanDown * q11EdgeS001G024082P01AtanH0) + ((q11EdgeS001G024082P01AtanDown * q11EdgeS001G024082P01AtanP6) / (13 : Rat))) + (q11EdgeS001G024082P01AtanUp - q11EdgeS001G024082P01AtanDown)) = N3.frac (958452059259747461264329738778763851821021833243294441457158616057707132765330305722789224923101701358397624318697199071751182049391317512684743096285511054049) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G024082P01AtanSeries.lo = N3.frac (958452059244122973831636807763782929616997550423718038896069246172521456894614644233434264627327632408790929134947245655801894368635975230335371020588290379039) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_12ef13814f00ef6c
  have hBridge52 : q11EdgeS001G024082P01AtanSeries.hi = N3.frac (958452059259747461264329738778763851821021833243294441457158616057707132765330305722789224923101701358397624318697199071751182049391317512684743096285511054049) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0f7262689e08f624
  have hInt53 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (958452059244122973831636807763782929616997550423718038896069246172521456894614644233434264627327632408790929134947245655801894368635975230335371020588290379039 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (958452059244122973831636807763782929616997550423718038896069246172521456894614644233434264627327632408790929134947245655801894368635975230335371020588290379039 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G024082P01AtanDown * q11EdgeS001G024082P01AtanH0) - ((q11EdgeS001G024082P01AtanDown * q11EdgeS001G024082P01AtanP6) / (13 : Rat))) = q11EdgeS001G024082P01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (958452059259747461264329738778763851821021833243294441457158616057707132765330305722789224923101701358397624318697199071751182049391317512684743096285511054049 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (958452059259747461264329738778763851821021833243294441457158616057707132765330305722789224923101701358397624318697199071751182049391317512684743096285511054049 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G024082P01AtanDown * q11EdgeS001G024082P01AtanH0) + ((q11EdgeS001G024082P01AtanDown * q11EdgeS001G024082P01AtanP6) / (13 : Rat))) + (q11EdgeS001G024082P01AtanUp - q11EdgeS001G024082P01AtanDown)) = q11EdgeS001G024082P01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_f643212ca3df75f7 : q11EdgeS001G024082P01AtanShifted.lo = N3.frac (958452059244122973831636807763782929616997550423718038896069246172521456894614644233434264627327632408790929134947245655801894368635975230335371020588290379039) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G024082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_56eb6a068ed553c6 : q11EdgeS001G024082P01AtanShifted.hi = N3.frac (958452059259747461264329738778763851821021833243294441457158616057707132765330305722789224923101701358397624318697199071751182049391317512684743096285511054049) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G024082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G024082P01AtanShifted_exact : atanS q11EdgeS001G024082P01AtanReduced = q11EdgeS001G024082P01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G024082P01AtanReduced q11EdgeS001G024082P01AtanRatio q11EdgeS001G024082P01AtanIndex q11EdgeS001G024082P01AtanSeries q11EdgeS001G024082P01AtanShifted
    q11EdgeS001G024082P01AtanIndex_exact q11EdgeS001G024082P01AtanRatio_exact q11EdgeS001G024082P01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G024082P01AtanSeries.lo = N3.frac (958452059244122973831636807763782929616997550423718038896069246172521456894614644233434264627327632408790929134947245655801894368635975230335371020588290379039) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_12ef13814f00ef6c
  have hBridge5 : q11EdgeS001G024082P01AtanSeries.hi = N3.frac (958452059259747461264329738778763851821021833243294441457158616057707132765330305722789224923101701358397624318697199071751182049391317512684743096285511054049) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0f7262689e08f624
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (958452059244122973831636807763782929616997550423718038896069246172521456894614644233434264627327632408790929134947245655801894368635975230335371020588290379039 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (958452059244122973831636807763782929616997550423718038896069246172521456894614644233434264627327632408790929134947245655801894368635975230335371020588290379039 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G024082P01AtanSeries.lo) = N3.frac (958452059244122973831636807763782929616997550423718038896069246172521456894614644233434264627327632408790929134947245655801894368635975230335371020588290379039) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (958452059259747461264329738778763851821021833243294441457158616057707132765330305722789224923101701358397624318697199071751182049391317512684743096285511054049 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (958452059259747461264329738778763851821021833243294441457158616057707132765330305722789224923101701358397624318697199071751182049391317512684743096285511054049 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G024082P01AtanSeries.hi) = N3.frac (958452059259747461264329738778763851821021833243294441457158616057707132765330305722789224923101701358397624318697199071751182049391317512684743096285511054049) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G024082P01AtanShifted.lo = N3.frac (958452059244122973831636807763782929616997550423718038896069246172521456894614644233434264627327632408790929134947245655801894368635975230335371020588290379039) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f643212ca3df75f7
  have hBridge17 : q11EdgeS001G024082P01AtanShifted.hi = N3.frac (958452059259747461264329738778763851821021833243294441457158616057707132765330305722789224923101701358397624318697199071751182049391317512684743096285511054049) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_56eb6a068ed553c6
  have hInt18 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (958452059244122973831636807763782929616997550423718038896069246172521456894614644233434264627327632408790929134947245655801894368635975230335371020588290379039 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (958452059244122973831636807763782929616997550423718038896069246172521456894614644233434264627327632408790929134947245655801894368635975230335371020588290379039 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G024082P01AtanSeries.lo) = q11EdgeS001G024082P01AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (958452059259747461264329738778763851821021833243294441457158616057707132765330305722789224923101701358397624318697199071751182049391317512684743096285511054049 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (958452059259747461264329738778763851821021833243294441457158616057707132765330305722789224923101701358397624318697199071751182049391317512684743096285511054049 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G024082P01AtanSeries.hi) = q11EdgeS001G024082P01AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G024082P01AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_0e2b8ce515105281 : q11EdgeS001G024082P01AtanPositive.lo = N3.frac (496416155050668108488833931542114694081080061433209712241539350859771935899047437136654563221074539783264494527407695498142760509606506684879366048592274638738732723512749923) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G024082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_cbe9bae5a5151f90 : q11EdgeS001G024082P01AtanPositive.hi = N3.frac (496416155050966121937903693042232285486237824276686624457576589535427849915881007340863205596601678308307795588800029549944493674909570011114924767283979869083787970418888861) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G024082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G024082P01AtanPositive_exact : atanP q11EdgeS001G024082P01AtanMagnitude = q11EdgeS001G024082P01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G024082P01AtanMagnitude q11EdgeS001G024082P01AtanReduced q11EdgeS001G024082P01AtanShifted q11EdgeS001G024082P01AtanPositive
    q11EdgeS001G024082P01AtanReduced_exact q11EdgeS001G024082P01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G024082P01AtanMagnitude = N3.frac (1268820338897402304527) (70863016637500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (70863016637500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 70863016637499999999 rfl
  have hInt7 : (1 : Int) * 70863016637500000000 < (1268820338897402304527 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1197957322259902304526 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G024082P01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G024082P01AtanShifted.lo = N3.frac (958452059244122973831636807763782929616997550423718038896069246172521456894614644233434264627327632408790929134947245655801894368635975230335371020588290379039) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f643212ca3df75f7
  have hBridge24 : q11EdgeS001G024082P01AtanShifted.hi = N3.frac (958452059259747461264329738778763851821021833243294441457158616057707132765330305722789224923101701358397624318697199071751182049391317512684743096285511054049) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_56eb6a068ed553c6
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (958452059259747461264329738778763851821021833243294441457158616057707132765330305722789224923101701358397624318697199071751182049391317512684743096285511054049 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (496416155050668108488833931542114694081080061433209712241539350859771935899047437136654563221074539783264494527407695498142760509606506684879366048592274638738732723512749923 : Int) * 100000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G024082P01AtanShifted.hi) = N3.frac (496416155050668108488833931542114694081080061433209712241539350859771935899047437136654563221074539783264494527407695498142760509606506684879366048592274638738732723512749923) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (958452059244122973831636807763782929616997550423718038896069246172521456894614644233434264627327632408790929134947245655801894368635975230335371020588290379039 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (496416155050966121937903693042232285486237824276686624457576589535427849915881007340863205596601678308307795588800029549944493674909570011114924767283979869083787970418888861 : Int) * 200000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G024082P01AtanShifted.lo) = N3.frac (496416155050966121937903693042232285486237824276686624457576589535427849915881007340863205596601678308307795588800029549944493674909570011114924767283979869083787970418888861) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G024082P01AtanPositive.lo = N3.frac (496416155050668108488833931542114694081080061433209712241539350859771935899047437136654563221074539783264494527407695498142760509606506684879366048592274638738732723512749923) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0e2b8ce515105281
  have hBridge46 : q11EdgeS001G024082P01AtanPositive.hi = N3.frac (496416155050966121937903693042232285486237824276686624457576589535427849915881007340863205596601678308307795588800029549944493674909570011114924767283979869083787970418888861) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cbe9bae5a5151f90
  have hInt47 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (496416155050668108488833931542114694081080061433209712241539350859771935899047437136654563221074539783264494527407695498142760509606506684879366048592274638738732723512749923 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (496416155050668108488833931542114694081080061433209712241539350859771935899047437136654563221074539783264494527407695498142760509606506684879366048592274638738732723512749923 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G024082P01AtanShifted.hi) = q11EdgeS001G024082P01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (496416155050966121937903693042232285486237824276686624457576589535427849915881007340863205596601678308307795588800029549944493674909570011114924767283979869083787970418888861 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (496416155050966121937903693042232285486237824276686624457576589535427849915881007340863205596601678308307795588800029549944493674909570011114924767283979869083787970418888861 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G024082P01AtanShifted.lo) = q11EdgeS001G024082P01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G024082P01AtanValue_exact : atanI q11EdgeS001G024082P01AtanArgument = q11EdgeS001G024082P01AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G024082P01AtanArgument q11EdgeS001G024082P01AtanMagnitude q11EdgeS001G024082P01AtanPositive q11EdgeS001G024082P01AtanValue
    q11EdgeS001G024082P01AtanMagnitude_exact q11EdgeS001G024082P01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G024082P01AtanArgument = N3.frac (1268820338897402304527) (70863016637500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (70863016637500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 70863016637499999999 rfl
  have hInt7 : (0 : Int) * 70863016637500000000 ≤ (1268820338897402304527 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1268820338897402304527 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G024082P01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G024082P01AtanPositive.lo = N3.frac (496416155050668108488833931542114694081080061433209712241539350859771935899047437136654563221074539783264494527407695498142760509606506684879366048592274638738732723512749923) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0e2b8ce515105281
  have hBridge10 : q11EdgeS001G024082P01AtanPositive.hi = N3.frac (496416155050966121937903693042232285486237824276686624457576589535427849915881007340863205596601678308307795588800029549944493674909570011114924767283979869083787970418888861) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cbe9bae5a5151f90
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1665765348364 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) ≤ (496416155050668108488833931542114694081080061433209712241539350859771935899047437136654563221074539783264494527407695498142760509606506684879366048592274638738732723512749923 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 77690348356616794867068317441840228022413976401782697455782428644762894583069388075874631019186455342762619841557216195355625192021525278065613061441878008901416527748661248 rfl
  have hInt13 : (496416155050668108488833931542114694081080061433209712241539350859771935899047437136654563221074539783264494527407695498142760509606506684879366048592274638738732723512749923 : Int) * 1099511627776 < ((1665765348364 : Int)+1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 249976051493787006321251971210602447114471892407128087971495037301660098437038534867940705222636550788041137239611546912667022188221602566572572550254659591098583472251338751 rfl
  have hBridge14 : (rdn q11EdgeS001G024082P01AtanPositive.lo) = N3.frac (1665765348364) 1099511627776 := root129_rdn_cert (1665765348364 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1665765348366 : Int)-1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) < (496416155050966121937903693042232285486237824276686624457576589535427849915881007340863205596601678308307795588800029549944493674909570011114924767283979869083787970418888861 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 77693200992046533653136570086876498999398161722235580531161487828113342073978569374954840511163140107872585024865591287709020000246490634973122375610065087319828135344603135 rfl
  have hInt17 : (496416155050966121937903693042232285486237824276686624457576589535427849915881007340863205596601678308307795588800029549944493674909570011114924767283979869083787970418888861 : Int) * 1099511627776 ≤ (1665765348366 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 249973198858357267535183718565566176137487707086675204896115978118309650946129353568860495730659866022931172056303171820313627379996637209665063236086472512680171864655396864 rfl
  have hBridge18 : (rup q11EdgeS001G024082P01AtanPositive.hi) = N3.frac (1665765348366) 1099511627776 := root129_rup_cert (1665765348366 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G024082P01AtanValue.lo = N3.frac (416441337091) (274877906944) := rfl
  have hBridge20 : q11EdgeS001G024082P01AtanValue.hi = N3.frac (832882674183) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1665765348364 : Int) * 274877906944 = (416441337091 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G024082P01AtanPositive.lo) = q11EdgeS001G024082P01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1665765348366 : Int) * 549755813888 = (832882674183 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G024082P01AtanPositive.hi) = q11EdgeS001G024082P01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G024082P01 : EV := ⟨⟨((-463566079851 : Rat) / 1099511627776), ((-57945759981 : Rat) / 137438953472)⟩, ⟨((1555149294051 : Rat) / 2199023255552), ((1555149294053 : Rat) / 2199023255552)⟩, ⟨((416441337091 : Rat) / 274877906944), ((832882674183 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS001G024082P01AtU_exact : edge q11EdgeS001G024082P01U q11EdgeS001G024082Y = q11EdgeS001G024082P01 := by
  refine q11Edge082_exact q11EdgeS001G024082P01U q11EdgeS001G024082Y q11EdgeS001G024082P01LogArgument q11EdgeS001G024082P01AtanArgument q11EdgeS001G024082P01LogValue q11EdgeS001G024082P01AtanValue q11EdgeS001G024082P01
    q11EdgeS001G024082P01LogArgument_exact q11EdgeS001G024082P01AtanArgument_exact q11EdgeS001G024082P01LogValue_exact q11EdgeS001G024082P01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G024082P01U = N3.frac (1268820338897402304527) (626532104155745802500) := rfl
  have hBridge5 : q11EdgeS001G024082Y = N3.frac (28345206655000000) (250612841662298321) := rfl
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
  have hInt17 : 0 < (626532104155745802500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 626532104155745802499 rfl
  have hInt18 : (0 : Int) * 626532104155745802500 ≤ (1268820338897402304527 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1268820338897402304527 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G024082P01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (250612841662298321 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 250612841662298320 rfl
  have hInt22 : (0 : Int) * 250612841662298321 ≤ (28345206655000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 28345206655000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G024082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G024082P01LogValue.lo = N3.frac (1555149294051) (1099511627776) := rfl
  have hBridge25 : q11EdgeS001G024082P01LogValue.hi = N3.frac (1555149294053) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1555149294051 : Int) * (2199023255552 : Int) = (1555149294051 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G024082P01LogValue.lo) = N3.frac (1555149294051) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1555149294053 : Int) * (2199023255552 : Int) = (1555149294053 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G024082P01LogValue.hi) = N3.frac (1555149294053) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G024082P01AtanValue.lo = N3.frac (416441337091) (274877906944) := rfl
  have hBridge37 : q11EdgeS001G024082P01AtanValue.hi = N3.frac (832882674183) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1555149294051 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-643873961501 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G024082P01LogValue.lo) - (1 : Rat)) = N3.frac (-643873961501) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (626532104155745802500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1377758667388412883060108820480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1268820338897402304527 : Int) * (-643873961501 : Int) * (1377758667388412883060108820480000 : Int) = (-816960378038911784213926276015027 : Int) * 626532104155745802500 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS001G024082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G024082P01LogValue.lo) - (1 : Rat))) = N3.frac (-816960378038911784213926276015027) (1377758667388412883060108820480000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (250612841662298321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1076373958897197564890710016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (28345206655000000 : Int) * (416441337091 : Int) * (1076373958897197564890710016 : Int) = (184439308742639242821953125 : Int) * 250612841662298321 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS001G024082Y * q11EdgeS001G024082P01AtanValue.lo) = N3.frac (184439308742639242821953125) (1076373958897197564890710016) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1377758667388412883060108820480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1076373958897197564890710016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (1377758667388412883060108820480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-816960378038911784213926276015027 : Int) * 1076373958897197564890710016 + (184439308742639242821953125 : Int) * 1377758667388412883060108820480000) * (1377758667388412883060108820480000 : Int) = (-580878062848333553401826276015027 : Int) * 1377758667388412883060108820480000 * 1076373958897197564890710016 := rfl
  have hBridge57 : ((q11EdgeS001G024082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G024082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS001G024082Y * q11EdgeS001G024082P01AtanValue.lo)) = N3.frac (-580878062848333553401826276015027) (1377758667388412883060108820480000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1555149294053 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-643873961499 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G024082P01LogValue.hi) - (1 : Rat)) = N3.frac (-643873961499) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (626532104155745802500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (1377758667388412883060108820480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (1268820338897402304527 : Int) * (-643873961499 : Int) * (1377758667388412883060108820480000 : Int) = (-816960378036374143536131471405973 : Int) * 626532104155745802500 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS001G024082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G024082P01LogValue.hi) - (1 : Rat))) = N3.frac (-816960378036374143536131471405973) (1377758667388412883060108820480000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (250612841662298321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2152747917794395129781420032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (28345206655000000 : Int) * (832882674183 : Int) * (2152747917794395129781420032 : Int) = (368878617485721379497890625 : Int) * 250612841662298321 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS001G024082Y * q11EdgeS001G024082P01AtanValue.hi) = N3.frac (368878617485721379497890625) (2152747917794395129781420032) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1377758667388412883060108820480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2152747917794395129781420032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1377758667388412883060108820480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-816960378036374143536131471405973 : Int) * 2152747917794395129781420032 + (368878617485721379497890625 : Int) * 1377758667388412883060108820480000) * (1377758667388412883060108820480000 : Int) = (-580878062845512460657481471405973 : Int) * 1377758667388412883060108820480000 * 2152747917794395129781420032 := rfl
  have hBridge77 : ((q11EdgeS001G024082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G024082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS001G024082Y * q11EdgeS001G024082P01AtanValue.hi)) = N3.frac (-580878062845512460657481471405973) (1377758667388412883060108820480000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1377758667388412883060108820480000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-463566079851 : Int) * 1377758667388412883060108820480000 ≤ (-580878062848333553401826276015027 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 243499870959299754930500741890048 rfl
  have hInt80 : (-580878062848333553401826276015027 : Int) * 1099511627776 < ((-463566079851 : Int)+1) * 1377758667388412883060108820480000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1134258796429113128129608078589951 rfl
  have hBridge81 : (rdn ((q11EdgeS001G024082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G024082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS001G024082Y * q11EdgeS001G024082P01AtanValue.lo))) = N3.frac (-463566079851) 1099511627776 := root129_rdn_cert (-463566079851 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1377758667388412883060108820480000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-463566079848 : Int)-1) * 1377758667388412883060108820480000 < (-580878062845512460657481471405973 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 589806811624093123119913948413951 rfl
  have hInt84 : (-580878062845512460657481471405973 : Int) * 1099511627776 ≤ (-463566079848 : Int) * 1377758667388412883060108820480000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 787951855764319759940194872066048 rfl
  have hBridge85 : (rup ((q11EdgeS001G024082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G024082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS001G024082Y * q11EdgeS001G024082P01AtanValue.hi))) = N3.frac (-463566079848) 1099511627776 := root129_rup_cert (-463566079848 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G024082P01.g.lo = N3.frac (-463566079851) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-463566079851 : Int) * 1099511627776 = (-463566079851 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G024082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G024082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS001G024082Y * q11EdgeS001G024082P01AtanValue.lo))) = q11EdgeS001G024082P01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G024082P01.g.hi = N3.frac (-57945759981) (137438953472) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-463566079848 : Int) * 137438953472 = (-57945759981 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G024082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G024082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS001G024082Y * q11EdgeS001G024082P01AtanValue.hi))) = q11EdgeS001G024082P01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G024082P01.l.lo = N3.frac (1555149294051) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1555149294051 : Int) * 2199023255552 = (1555149294051 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G024082P01LogValue.lo) = q11EdgeS001G024082P01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G024082P01.l.hi = N3.frac (1555149294053) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1555149294053 : Int) * 2199023255552 = (1555149294053 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G024082P01LogValue.hi) = q11EdgeS001G024082P01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G024082P01.a.lo = N3.frac (416441337091) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (416441337091 : Int) * 274877906944 = (416441337091 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS001G024082P01AtanValue.lo = q11EdgeS001G024082P01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G024082P01.a.hi = N3.frac (832882674183) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (832882674183 : Int) * 549755813888 = (832882674183 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS001G024082P01AtanValue.hi = q11EdgeS001G024082P01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G024082P01_exact : edge (q11EdgeS001G024082X - pinnedEdge 1) q11EdgeS001G024082Y = q11EdgeS001G024082P01 := by
  rw [q11EdgeS001G024082P01U_exact]
  exact q11EdgeS001G024082P01AtU_exact

end Li2Lean.P0.Q11Data
end
