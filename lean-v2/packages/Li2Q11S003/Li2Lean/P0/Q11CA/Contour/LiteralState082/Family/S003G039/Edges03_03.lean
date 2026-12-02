/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S003G039.Coordinates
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
def q11EdgeS003G039082P03U : Rat := ((2167522610528060397279 : Rat) / 1326402721197032511250)
def q11EdgeS003G039082P03LogArgument : Rat := ((5198983654937075541682133989554455310603841 : Rat) / 1759344178798892759133748032989481376562500)
def q11EdgeS003G039082P03AtanArgument : Rat := ((2167522610528060397279 : Rat) / 707693003912500000000)
theorem q11EdgeS003G039082P03U_exact : q11EdgeS003G039082X - pinnedEdge 3 = q11EdgeS003G039082P03U := by
  have hBridge1 : q11EdgeS003G039082X = N3.frac (11986097245104822867241) (5305610884788130045000) := rfl
  have hBridge2 : pinnedEdge 3 = N3.frac (20) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5305610884788130045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1326402721197032511250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((11986097245104822867241 : Int) * 32 - (20 : Int) * 5305610884788130045000) * (1326402721197032511250 : Int) = (2167522610528060397279 : Int) * 5305610884788130045000 * 32 := rfl
  have hBridge7 : (q11EdgeS003G039082X - pinnedEdge 3) = N3.frac (2167522610528060397279) (1326402721197032511250) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G039082P03U = N3.frac (2167522610528060397279) (1326402721197032511250) := rfl
  have hInt9 : (1326402721197032511250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1326402721197032511250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2167522610528060397279 : Int) * 1326402721197032511250 = (2167522610528060397279 : Int) * 1326402721197032511250 := rfl
  have hBridge12 : (q11EdgeS003G039082X - pinnedEdge 3) = q11EdgeS003G039082P03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G039082P03LogArgument_exact : q11EdgeS003G039082P03U ^ 2 + q11EdgeS003G039082Y ^ 2 = q11EdgeS003G039082P03LogArgument := by
  have hBridge1 : q11EdgeS003G039082P03U = N3.frac (2167522610528060397279) (1326402721197032511250) := rfl
  have hInt2 : (1326402721197032511250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1326402721197032511250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1759344178798892759133748032989481376562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2167522610528060397279 : Int) * (2167522610528060397279 : Int) * (1759344178798892759133748032989481376562500 : Int) = (4698154267150377801374477739554455310603841 : Int) * 1326402721197032511250 * 1326402721197032511250 := rfl
  have hBridge6 : (q11EdgeS003G039082P03U * q11EdgeS003G039082P03U) = N3.frac (4698154267150377801374477739554455310603841) (1759344178798892759133748032989481376562500) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G039082P03U ^ 2) = (q11EdgeS003G039082P03U * q11EdgeS003G039082P03U) := pow_two q11EdgeS003G039082P03U
  have hBridge8 : (q11EdgeS003G039082P03U ^ 2) = N3.frac (4698154267150377801374477739554455310603841) (1759344178798892759133748032989481376562500) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G039082Y = N3.frac (566154403130000000) (1061122176957626009) := rfl
  have hInt10 : (1061122176957626009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1061122176957626009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1125980274431291365845598741113268081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (566154403130000000 : Int) * (566154403130000000 : Int) * (1125980274431291365845598741113268081 : Int) = (320530808183486553796900000000000000 : Int) * 1061122176957626009 * 1061122176957626009 := rfl
  have hBridge14 : (q11EdgeS003G039082Y * q11EdgeS003G039082Y) = N3.frac (320530808183486553796900000000000000) (1125980274431291365845598741113268081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS003G039082Y ^ 2) = (q11EdgeS003G039082Y * q11EdgeS003G039082Y) := pow_two q11EdgeS003G039082Y
  have hBridge16 : (q11EdgeS003G039082Y ^ 2) = N3.frac (320530808183486553796900000000000000) (1125980274431291365845598741113268081) := hBridge15.trans hBridge14
  have hInt17 : (1759344178798892759133748032989481376562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1125980274431291365845598741113268081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1759344178798892759133748032989481376562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((4698154267150377801374477739554455310603841 : Int) * 1125980274431291365845598741113268081 + (320530808183486553796900000000000000 : Int) * 1759344178798892759133748032989481376562500) * (1759344178798892759133748032989481376562500 : Int) = (5198983654937075541682133989554455310603841 : Int) * 1759344178798892759133748032989481376562500 * 1125980274431291365845598741113268081 := rfl
  have hBridge21 : ((q11EdgeS003G039082P03U ^ 2) + (q11EdgeS003G039082Y ^ 2)) = N3.frac (5198983654937075541682133989554455310603841) (1759344178798892759133748032989481376562500) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G039082P03LogArgument = N3.frac (5198983654937075541682133989554455310603841) (1759344178798892759133748032989481376562500) := rfl
  have hInt23 : (1759344178798892759133748032989481376562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1759344178798892759133748032989481376562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5198983654937075541682133989554455310603841 : Int) * 1759344178798892759133748032989481376562500 = (5198983654937075541682133989554455310603841 : Int) * 1759344178798892759133748032989481376562500 := rfl
  have hBridge26 : ((q11EdgeS003G039082P03U ^ 2) + (q11EdgeS003G039082Y ^ 2)) = q11EdgeS003G039082P03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G039082P03AtanArgument_exact : q11EdgeS003G039082P03U / q11EdgeS003G039082Y = q11EdgeS003G039082P03AtanArgument := by
  have hBridge1 : q11EdgeS003G039082P03U = N3.frac (2167522610528060397279) (1326402721197032511250) := rfl
  have hBridge2 : q11EdgeS003G039082Y = N3.frac (566154403130000000) (1061122176957626009) := rfl
  have hInt3 : (1326402721197032511250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1061122176957626009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (707693003912500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (566154403130000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (2167522610528060397279 : Int) * 1061122176957626009 * (707693003912500000000 : Int) = (2167522610528060397279 : Int) * 1326402721197032511250 * (566154403130000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G039082P03U / q11EdgeS003G039082Y) = N3.frac (2167522610528060397279) (707693003912500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G039082P03AtanArgument = N3.frac (2167522610528060397279) (707693003912500000000) := rfl
  have hInt10 : (707693003912500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (707693003912500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2167522610528060397279 : Int) * 707693003912500000000 = (2167522610528060397279 : Int) * 707693003912500000000 := rfl
  have hBridge13 : (q11EdgeS003G039082P03U / q11EdgeS003G039082Y) = q11EdgeS003G039082P03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G039082P03LogK : Int := 2
def q11EdgeS003G039082P03LogDown : Rat := ((203070803673 : Rat) / 274877906944)
def q11EdgeS003G039082P03LogUp : Rat := ((812283214693 : Rat) / 1099511627776)
def q11EdgeS003G039082P03LogY : Rat := ((-71807103271 : Rat) / 477948710617)
theorem q11EdgeS003G039082P03LogK_exact : logRed q11EdgeS003G039082P03LogArgument = q11EdgeS003G039082P03LogK := by
  have hBridge1 : q11EdgeS003G039082P03LogArgument = N3.frac (5198983654937075541682133989554455310603841) (1759344178798892759133748032989481376562500) := rfl
  have hInt2 : (1759344178798892759133748032989481376562500 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (206520160665656234423862748158080971372761 : Int) * 5198983654937075541682133989554455310603841 + (-610281349524650066626867100712500254853990 : Int) * 1759344178798892759133748032989481376562500 = 1 := rfl
  have hBridge4 : q11EdgeS003G039082P03LogArgument.num = (5198983654937075541682133989554455310603841 : Int) ∧ q11EdgeS003G039082P03LogArgument.den = (1759344178798892759133748032989481376562500 : Nat) := N3.canonical hInt2 (206520160665656234423862748158080971372761) (-610281349524650066626867100712500254853990) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 141 ≤ 5198983654937075541682133989554455310603841 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (5198983654937075541682133989554455310603841 : Nat) < 2 ^ (141 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 5198983654937075541682133989554455310603841 = 141 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1759344178798892759133748032989481376562500 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1759344178798892759133748032989481376562500 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1759344178798892759133748032989481376562500 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (1759344178798892759133748032989481376562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3518688357597785518267496065978962753125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5198983654937075541682133989554455310603841 : Int) * 1 * (3518688357597785518267496065978962753125000 : Int) = (5198983654937075541682133989554455310603841 : Int) * 1759344178798892759133748032989481376562500 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS003G039082P03LogArgument / pow2z (1 : Int)) = N3.frac (5198983654937075541682133989554455310603841) (3518688357597785518267496065978962753125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (3518688357597785518267496065978962753125000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3518688357597785518267496065978962753124999 rfl
  have hInt41 : (4 : Int) * 3518688357597785518267496065978962753125000 < (5198983654937075541682133989554455310603841 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1522197534420084551976417704747514919311522 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS003G039082P03LogArgument / pow2z (1 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (141 : Int) - 140 = 1 := rfl
  have he : (Nat.log2 q11EdgeS003G039082P03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G039082P03LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 5198983654937075541682133989554455310603841 : Int) - (Nat.log2 1759344178798892759133748032989481376562500 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS003G039082P03LogArgument (1) he hBridge42
theorem q11EdgeS003G039082P03LogDown_exact : rdn (q11EdgeS003G039082P03LogArgument / pow2z q11EdgeS003G039082P03LogK) = q11EdgeS003G039082P03LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G039082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G039082P03LogK]
  have hBridge8 : pow2z q11EdgeS003G039082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G039082P03LogArgument = N3.frac (5198983654937075541682133989554455310603841) (1759344178798892759133748032989481376562500) := rfl
  have hInt10 : (1759344178798892759133748032989481376562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (7037376715195571036534992131957925506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5198983654937075541682133989554455310603841 : Int) * 1 * (7037376715195571036534992131957925506250000 : Int) = (5198983654937075541682133989554455310603841 : Int) * 1759344178798892759133748032989481376562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G039082P03LogArgument / pow2z q11EdgeS003G039082P03LogK) = N3.frac (5198983654937075541682133989554455310603841) (7037376715195571036534992131957925506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (7037376715195571036534992131957925506250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (812283214692 : Int) * 7037376715195571036534992131957925506250000 ≤ (5198983654937075541682133989554455310603841 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2996060650710090338645741250865353562887616 rfl
  have hInt18 : (5198983654937075541682133989554455310603841 : Int) * 1099511627776 < ((812283214692 : Int)+1) * 7037376715195571036534992131957925506250000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4041316064485480697889250881092571943362383 rfl
  have hBridge19 : (rdn (q11EdgeS003G039082P03LogArgument / pow2z q11EdgeS003G039082P03LogK)) = N3.frac (812283214692) 1099511627776 := root129_rdn_cert (812283214692 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G039082P03LogDown = N3.frac (203070803673) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (812283214692 : Int) * 274877906944 = (203070803673 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G039082P03LogArgument / pow2z q11EdgeS003G039082P03LogK)) = q11EdgeS003G039082P03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G039082P03LogUp_exact : rup (q11EdgeS003G039082P03LogArgument / pow2z q11EdgeS003G039082P03LogK) = q11EdgeS003G039082P03LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G039082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G039082P03LogK]
  have hBridge8 : pow2z q11EdgeS003G039082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G039082P03LogArgument = N3.frac (5198983654937075541682133989554455310603841) (1759344178798892759133748032989481376562500) := rfl
  have hInt10 : (1759344178798892759133748032989481376562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (7037376715195571036534992131957925506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5198983654937075541682133989554455310603841 : Int) * 1 * (7037376715195571036534992131957925506250000 : Int) = (5198983654937075541682133989554455310603841 : Int) * 1759344178798892759133748032989481376562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G039082P03LogArgument / pow2z q11EdgeS003G039082P03LogK) = N3.frac (5198983654937075541682133989554455310603841) (7037376715195571036534992131957925506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (7037376715195571036534992131957925506250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((812283214693 : Int)-1) * 7037376715195571036534992131957925506250000 < (5198983654937075541682133989554455310603841 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2996060650710090338645741250865353562887615 rfl
  have hInt18 : (5198983654937075541682133989554455310603841 : Int) * 1099511627776 ≤ (812283214693 : Int) * 7037376715195571036534992131957925506250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4041316064485480697889250881092571943362384 rfl
  have hBridge19 : (rup (q11EdgeS003G039082P03LogArgument / pow2z q11EdgeS003G039082P03LogK)) = N3.frac (812283214693) 1099511627776 := root129_rup_cert (812283214693 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G039082P03LogUp = N3.frac (812283214693) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (812283214693 : Int) * 1099511627776 = (812283214693 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G039082P03LogArgument / pow2z q11EdgeS003G039082P03LogK)) = q11EdgeS003G039082P03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G039082P03LogY_exact : logCoordinate q11EdgeS003G039082P03LogDown = q11EdgeS003G039082P03LogY := by
  have hBridge1 : q11EdgeS003G039082P03LogDown = N3.frac (203070803673) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((203070803673 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-71807103271 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS003G039082P03LogDown - (1 : Rat)) = N3.frac (-71807103271) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((203070803673 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (477948710617 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS003G039082P03LogDown + (1 : Rat)) = N3.frac (477948710617) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (477948710617 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (477948710617 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-71807103271 : Int) * 274877906944 * (477948710617 : Int) = (-71807103271 : Int) * 274877906944 * (477948710617 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G039082P03LogDown - (1 : Rat)) / (q11EdgeS003G039082P03LogDown + (1 : Rat))) = N3.frac (-71807103271) (477948710617) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G039082P03LogDown = ((q11EdgeS003G039082P03LogDown - (1 : Rat)) / (q11EdgeS003G039082P03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G039082P03LogDown = N3.frac (-71807103271) (477948710617) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G039082P03LogY = N3.frac (-71807103271) (477948710617) := rfl
  have hInt23 : (477948710617 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (477948710617 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-71807103271 : Int) * 477948710617 = (-71807103271 : Int) * 477948710617 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G039082P03LogDown = q11EdgeS003G039082P03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G039082P03LogH0 : Rat := ((310254580076285606153842480280927852906626967910585935909645977812382814966673847247932513001897254779097267942799699956 : Rat) / 307905993177470590102604318322470550251258999236009359218276937954017710054558289392446588436024368424142666247462312255)
def q11EdgeS003G039082P03LogH1 : Rat := ((455482629327853107696910161129742828419883573116290330090815801025507724158331469831327330009861 : Rat) / 1347893421063413018146190223166733856933114718993847564389240199062687540815164038934217136181295)
def q11EdgeS003G039082P03LogH2 : Rat := ((1199478344876089737038774008562894205016145338566723481840448312551831456 : Rat) / 5900556386698377764452854372443207607417153848462037002741901210942170655)
def q11EdgeS003G039082P03LogH3 : Rat := ((751205999514591039036702334156247803955240743865 : Rat) / 5166071015487067204404015723455496007493562437379)
def q11EdgeS003G039082P03LogH4 : Rat := ((2559191010506529423822548 : Rat) / 22615062028064828043548211)
def q11EdgeS003G039082P03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G039082P03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G039082P03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G039082P03LogP1 : Rat := ((5156260080172058899441 : Rat) / 228434969980452808520689)
def q11EdgeS003G039082P03LogP2 : Rat := ((26587018014375967269222329495436848150112481 : Rat) / 52182535509970375802060764883388848560541034721)
def q11EdgeS003G039082P03LogP3 : Rat := ((137089579638342199200649280266669794442373970214284670241218023121 : Rat) / 11920315932723995483743140146349914358418492623155630308569497395842769)
def q11EdgeS003G039082P03LogP4 : Rat := ((706869526896752201315118275519972520720330726872937654531171998494110886733532951975361 : Rat) / 2723017012249319228578162067003502741279019634331005180584323634470075840030634422089327547841)
def q11EdgeS003G039082P03LogP5 : Rat := ((3644803123427832850139503396337648874607926455302014333807206507734245401246290786126299355035468520608673201 : Rat) / 622032309449435535560816804691859697477290907547493654986418056472763050615269271499892097850554279644732659085782449)
def q11EdgeS003G039082P03LogP6 : Rat := ((18793552845417368100183055997142946330889914328448212889272226197691575562565198746819907444943483095564669763257844818403290580641 : Rat) / 142093931935953538423642970424967855054921883021433699662080776905009585863490606862863839855833854246055860363350917401957399525883769587361)
theorem q11EdgeS003G039082P03LogH6_exact : hsum (q11EdgeS003G039082P03LogY ^ 2) 6 0 = q11EdgeS003G039082P03LogH6 := by
  have hBridge1 : q11EdgeS003G039082P03LogY = N3.frac (-71807103271) (477948710617) := rfl
  have hInt2 : (477948710617 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (477948710617 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (228434969980452808520689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-71807103271 : Int) * (-71807103271 : Int) * (228434969980452808520689 : Int) = (5156260080172058899441 : Int) * 477948710617 * 477948710617 := rfl
  have hBridge6 : (q11EdgeS003G039082P03LogY * q11EdgeS003G039082P03LogY) = N3.frac (5156260080172058899441) (228434969980452808520689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G039082P03LogY ^ 2) = (q11EdgeS003G039082P03LogY * q11EdgeS003G039082P03LogY) := pow_two q11EdgeS003G039082P03LogY
  have hBridge8 : (q11EdgeS003G039082P03LogY ^ 2) = N3.frac (5156260080172058899441) (228434969980452808520689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G039082P03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G039082P03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G039082P03LogH5_exact : hsum (q11EdgeS003G039082P03LogY ^ 2) 5 1 = q11EdgeS003G039082P03LogH5 := by
  have hBridge1 : q11EdgeS003G039082P03LogY = N3.frac (-71807103271) (477948710617) := rfl
  have hInt2 : (477948710617 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (477948710617 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (228434969980452808520689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-71807103271 : Int) * (-71807103271 : Int) * (228434969980452808520689 : Int) = (5156260080172058899441 : Int) * 477948710617 * 477948710617 := rfl
  have hBridge6 : (q11EdgeS003G039082P03LogY * q11EdgeS003G039082P03LogY) = N3.frac (5156260080172058899441) (228434969980452808520689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G039082P03LogY ^ 2) = (q11EdgeS003G039082P03LogY * q11EdgeS003G039082P03LogY) := pow_two q11EdgeS003G039082P03LogY
  have hBridge8 : (q11EdgeS003G039082P03LogY ^ 2) = N3.frac (5156260080172058899441) (228434969980452808520689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G039082P03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G039082P03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (228434969980452808520689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (5156260080172058899441 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 228434969980452808520689 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G039082P03LogY ^ 2) * q11EdgeS003G039082P03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G039082P03LogY ^ 2) * q11EdgeS003G039082P03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G039082P03LogY ^ 2) * q11EdgeS003G039082P03LogH6)) = q11EdgeS003G039082P03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G039082P03LogY ^ 2) 5 0 q11EdgeS003G039082P03LogH6 q11EdgeS003G039082P03LogH5 q11EdgeS003G039082P03LogH6_exact hBridge32
theorem q11EdgeS003G039082P03LogH4_exact : hsum (q11EdgeS003G039082P03LogY ^ 2) 4 2 = q11EdgeS003G039082P03LogH4 := by
  have hBridge1 : q11EdgeS003G039082P03LogY = N3.frac (-71807103271) (477948710617) := rfl
  have hInt2 : (477948710617 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (477948710617 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (228434969980452808520689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-71807103271 : Int) * (-71807103271 : Int) * (228434969980452808520689 : Int) = (5156260080172058899441 : Int) * 477948710617 * 477948710617 := rfl
  have hBridge6 : (q11EdgeS003G039082P03LogY * q11EdgeS003G039082P03LogY) = N3.frac (5156260080172058899441) (228434969980452808520689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G039082P03LogY ^ 2) = (q11EdgeS003G039082P03LogY * q11EdgeS003G039082P03LogY) := pow_two q11EdgeS003G039082P03LogY
  have hBridge8 : (q11EdgeS003G039082P03LogY ^ 2) = N3.frac (5156260080172058899441) (228434969980452808520689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G039082P03LogH4 = N3.frac (2559191010506529423822548) (22615062028064828043548211) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G039082P03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (228434969980452808520689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2512784669784980893727579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (5156260080172058899441 : Int) * (1 : Int) * (2512784669784980893727579 : Int) = (5156260080172058899441 : Int) * 228434969980452808520689 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G039082P03LogY ^ 2) * q11EdgeS003G039082P03LogH5) = N3.frac (5156260080172058899441) (2512784669784980893727579) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2512784669784980893727579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (22615062028064828043548211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2512784669784980893727579 + (5156260080172058899441 : Int) * 9) * (22615062028064828043548211 : Int) = (2559191010506529423822548 : Int) * 9 * 2512784669784980893727579 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G039082P03LogY ^ 2) * q11EdgeS003G039082P03LogH5)) = N3.frac (2559191010506529423822548) (22615062028064828043548211) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (22615062028064828043548211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (22615062028064828043548211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2559191010506529423822548 : Int) * 22615062028064828043548211 = (2559191010506529423822548 : Int) * 22615062028064828043548211 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G039082P03LogY ^ 2) * q11EdgeS003G039082P03LogH5)) = q11EdgeS003G039082P03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G039082P03LogY ^ 2) 4 1 q11EdgeS003G039082P03LogH5 q11EdgeS003G039082P03LogH4 q11EdgeS003G039082P03LogH5_exact hBridge32
theorem q11EdgeS003G039082P03LogH3_exact : hsum (q11EdgeS003G039082P03LogY ^ 2) 3 3 = q11EdgeS003G039082P03LogH3 := by
  have hBridge1 : q11EdgeS003G039082P03LogY = N3.frac (-71807103271) (477948710617) := rfl
  have hInt2 : (477948710617 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (477948710617 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (228434969980452808520689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-71807103271 : Int) * (-71807103271 : Int) * (228434969980452808520689 : Int) = (5156260080172058899441 : Int) * 477948710617 * 477948710617 := rfl
  have hBridge6 : (q11EdgeS003G039082P03LogY * q11EdgeS003G039082P03LogY) = N3.frac (5156260080172058899441) (228434969980452808520689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G039082P03LogY ^ 2) = (q11EdgeS003G039082P03LogY * q11EdgeS003G039082P03LogY) := pow_two q11EdgeS003G039082P03LogY
  have hBridge8 : (q11EdgeS003G039082P03LogY ^ 2) = N3.frac (5156260080172058899441) (228434969980452808520689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G039082P03LogH3 = N3.frac (751205999514591039036702334156247803955240743865) (5166071015487067204404015723455496007493562437379) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G039082P03LogH4 = N3.frac (2559191010506529423822548) (22615062028064828043548211) := rfl
  have hInt19 : (228434969980452808520689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (22615062028064828043548211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5166071015487067204404015723455496007493562437379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (5156260080172058899441 : Int) * (2559191010506529423822548 : Int) * (5166071015487067204404015723455496007493562437379 : Int) = (13195854445010009836128659376891231456160395668 : Int) * 228434969980452808520689 * 22615062028064828043548211 := rfl
  have hBridge23 : ((q11EdgeS003G039082P03LogY ^ 2) * q11EdgeS003G039082P03LogH4) = N3.frac (13195854445010009836128659376891231456160395668) (5166071015487067204404015723455496007493562437379) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5166071015487067204404015723455496007493562437379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5166071015487067204404015723455496007493562437379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 5166071015487067204404015723455496007493562437379 + (13195854445010009836128659376891231456160395668 : Int) * 7) * (5166071015487067204404015723455496007493562437379 : Int) = (751205999514591039036702334156247803955240743865 : Int) * 7 * 5166071015487067204404015723455496007493562437379 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G039082P03LogY ^ 2) * q11EdgeS003G039082P03LogH4)) = N3.frac (751205999514591039036702334156247803955240743865) (5166071015487067204404015723455496007493562437379) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5166071015487067204404015723455496007493562437379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5166071015487067204404015723455496007493562437379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (751205999514591039036702334156247803955240743865 : Int) * 5166071015487067204404015723455496007493562437379 = (751205999514591039036702334156247803955240743865 : Int) * 5166071015487067204404015723455496007493562437379 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G039082P03LogY ^ 2) * q11EdgeS003G039082P03LogH4)) = q11EdgeS003G039082P03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G039082P03LogY ^ 2) 3 2 q11EdgeS003G039082P03LogH4 q11EdgeS003G039082P03LogH3 q11EdgeS003G039082P03LogH4_exact hBridge32
theorem q11EdgeS003G039082P03LogH2_exact : hsum (q11EdgeS003G039082P03LogY ^ 2) 2 4 = q11EdgeS003G039082P03LogH2 := by
  have hBridge1 : q11EdgeS003G039082P03LogY = N3.frac (-71807103271) (477948710617) := rfl
  have hInt2 : (477948710617 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (477948710617 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (228434969980452808520689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-71807103271 : Int) * (-71807103271 : Int) * (228434969980452808520689 : Int) = (5156260080172058899441 : Int) * 477948710617 * 477948710617 := rfl
  have hBridge6 : (q11EdgeS003G039082P03LogY * q11EdgeS003G039082P03LogY) = N3.frac (5156260080172058899441) (228434969980452808520689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G039082P03LogY ^ 2) = (q11EdgeS003G039082P03LogY * q11EdgeS003G039082P03LogY) := pow_two q11EdgeS003G039082P03LogY
  have hBridge8 : (q11EdgeS003G039082P03LogY ^ 2) = N3.frac (5156260080172058899441) (228434969980452808520689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G039082P03LogH2 = N3.frac (1199478344876089737038774008562894205016145338566723481840448312551831456) (5900556386698377764452854372443207607417153848462037002741901210942170655) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G039082P03LogH3 = N3.frac (751205999514591039036702334156247803955240743865) (5166071015487067204404015723455496007493562437379) := rfl
  have hInt19 : (228434969980452808520689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5166071015487067204404015723455496007493562437379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1180111277339675552890570874488641521483430769692407400548380242188434131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (5156260080172058899441 : Int) * (751205999514591039036702334156247803955240743865 : Int) * (1180111277339675552890570874488641521483430769692407400548380242188434131 : Int) = (3873413507282836829640626814850536706542913774863216258413614072679465 : Int) * 228434969980452808520689 * 5166071015487067204404015723455496007493562437379 := rfl
  have hBridge23 : ((q11EdgeS003G039082P03LogY ^ 2) * q11EdgeS003G039082P03LogH3) = N3.frac (3873413507282836829640626814850536706542913774863216258413614072679465) (1180111277339675552890570874488641521483430769692407400548380242188434131) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1180111277339675552890570874488641521483430769692407400548380242188434131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5900556386698377764452854372443207607417153848462037002741901210942170655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1180111277339675552890570874488641521483430769692407400548380242188434131 + (3873413507282836829640626814850536706542913774863216258413614072679465 : Int) * 5) * (5900556386698377764452854372443207607417153848462037002741901210942170655 : Int) = (1199478344876089737038774008562894205016145338566723481840448312551831456 : Int) * 5 * 1180111277339675552890570874488641521483430769692407400548380242188434131 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G039082P03LogY ^ 2) * q11EdgeS003G039082P03LogH3)) = N3.frac (1199478344876089737038774008562894205016145338566723481840448312551831456) (5900556386698377764452854372443207607417153848462037002741901210942170655) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5900556386698377764452854372443207607417153848462037002741901210942170655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5900556386698377764452854372443207607417153848462037002741901210942170655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1199478344876089737038774008562894205016145338566723481840448312551831456 : Int) * 5900556386698377764452854372443207607417153848462037002741901210942170655 = (1199478344876089737038774008562894205016145338566723481840448312551831456 : Int) * 5900556386698377764452854372443207607417153848462037002741901210942170655 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G039082P03LogY ^ 2) * q11EdgeS003G039082P03LogH3)) = q11EdgeS003G039082P03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G039082P03LogY ^ 2) 2 3 q11EdgeS003G039082P03LogH3 q11EdgeS003G039082P03LogH2 q11EdgeS003G039082P03LogH3_exact hBridge32
theorem q11EdgeS003G039082P03LogH1_exact : hsum (q11EdgeS003G039082P03LogY ^ 2) 1 5 = q11EdgeS003G039082P03LogH1 := by
  have hBridge1 : q11EdgeS003G039082P03LogY = N3.frac (-71807103271) (477948710617) := rfl
  have hInt2 : (477948710617 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (477948710617 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (228434969980452808520689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-71807103271 : Int) * (-71807103271 : Int) * (228434969980452808520689 : Int) = (5156260080172058899441 : Int) * 477948710617 * 477948710617 := rfl
  have hBridge6 : (q11EdgeS003G039082P03LogY * q11EdgeS003G039082P03LogY) = N3.frac (5156260080172058899441) (228434969980452808520689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G039082P03LogY ^ 2) = (q11EdgeS003G039082P03LogY * q11EdgeS003G039082P03LogY) := pow_two q11EdgeS003G039082P03LogY
  have hBridge8 : (q11EdgeS003G039082P03LogY ^ 2) = N3.frac (5156260080172058899441) (228434969980452808520689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G039082P03LogH1 = N3.frac (455482629327853107696910161129742828419883573116290330090815801025507724158331469831327330009861) (1347893421063413018146190223166733856933114718993847564389240199062687540815164038934217136181295) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G039082P03LogH2 = N3.frac (1199478344876089737038774008562894205016145338566723481840448312551831456) (5900556386698377764452854372443207607417153848462037002741901210942170655) := rfl
  have hInt19 : (228434969980452808520689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5900556386698377764452854372443207607417153848462037002741901210942170655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1347893421063413018146190223166733856933114718993847564389240199062687540815164038934217136181295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (5156260080172058899441 : Int) * (1199478344876089737038774008562894205016145338566723481840448312551831456 : Int) * (1347893421063413018146190223166733856933114718993847564389240199062687540815164038934217136181295 : Int) = (6184822306715434981513420074164876108845333451674475294402401337945210553276790186588284616096 : Int) * 228434969980452808520689 * 5900556386698377764452854372443207607417153848462037002741901210942170655 := rfl
  have hBridge23 : ((q11EdgeS003G039082P03LogY ^ 2) * q11EdgeS003G039082P03LogH2) = N3.frac (6184822306715434981513420074164876108845333451674475294402401337945210553276790186588284616096) (1347893421063413018146190223166733856933114718993847564389240199062687540815164038934217136181295) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1347893421063413018146190223166733856933114718993847564389240199062687540815164038934217136181295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1347893421063413018146190223166733856933114718993847564389240199062687540815164038934217136181295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1347893421063413018146190223166733856933114718993847564389240199062687540815164038934217136181295 + (6184822306715434981513420074164876108845333451674475294402401337945210553276790186588284616096 : Int) * 3) * (1347893421063413018146190223166733856933114718993847564389240199062687540815164038934217136181295 : Int) = (455482629327853107696910161129742828419883573116290330090815801025507724158331469831327330009861 : Int) * 3 * 1347893421063413018146190223166733856933114718993847564389240199062687540815164038934217136181295 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G039082P03LogY ^ 2) * q11EdgeS003G039082P03LogH2)) = N3.frac (455482629327853107696910161129742828419883573116290330090815801025507724158331469831327330009861) (1347893421063413018146190223166733856933114718993847564389240199062687540815164038934217136181295) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1347893421063413018146190223166733856933114718993847564389240199062687540815164038934217136181295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1347893421063413018146190223166733856933114718993847564389240199062687540815164038934217136181295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (455482629327853107696910161129742828419883573116290330090815801025507724158331469831327330009861 : Int) * 1347893421063413018146190223166733856933114718993847564389240199062687540815164038934217136181295 = (455482629327853107696910161129742828419883573116290330090815801025507724158331469831327330009861 : Int) * 1347893421063413018146190223166733856933114718993847564389240199062687540815164038934217136181295 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G039082P03LogY ^ 2) * q11EdgeS003G039082P03LogH2)) = q11EdgeS003G039082P03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G039082P03LogY ^ 2) 1 4 q11EdgeS003G039082P03LogH2 q11EdgeS003G039082P03LogH1 q11EdgeS003G039082P03LogH2_exact hBridge32
theorem q11EdgeS003G039082P03LogH0_exact : hsum (q11EdgeS003G039082P03LogY ^ 2) 0 6 = q11EdgeS003G039082P03LogH0 := by
  have hBridge1 : q11EdgeS003G039082P03LogY = N3.frac (-71807103271) (477948710617) := rfl
  have hInt2 : (477948710617 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (477948710617 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (228434969980452808520689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-71807103271 : Int) * (-71807103271 : Int) * (228434969980452808520689 : Int) = (5156260080172058899441 : Int) * 477948710617 * 477948710617 := rfl
  have hBridge6 : (q11EdgeS003G039082P03LogY * q11EdgeS003G039082P03LogY) = N3.frac (5156260080172058899441) (228434969980452808520689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G039082P03LogY ^ 2) = (q11EdgeS003G039082P03LogY * q11EdgeS003G039082P03LogY) := pow_two q11EdgeS003G039082P03LogY
  have hBridge8 : (q11EdgeS003G039082P03LogY ^ 2) = N3.frac (5156260080172058899441) (228434969980452808520689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G039082P03LogH0 = N3.frac (310254580076285606153842480280927852906626967910585935909645977812382814966673847247932513001897254779097267942799699956) (307905993177470590102604318322470550251258999236009359218276937954017710054558289392446588436024368424142666247462312255) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G039082P03LogH1 = N3.frac (455482629327853107696910161129742828419883573116290330090815801025507724158331469831327330009861) (1347893421063413018146190223166733856933114718993847564389240199062687540815164038934217136181295) := rfl
  have hInt19 : (228434969980452808520689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1347893421063413018146190223166733856933114718993847564389240199062687540815164038934217136181295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (307905993177470590102604318322470550251258999236009359218276937954017710054558289392446588436024368424142666247462312255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (5156260080172058899441 : Int) * (455482629327853107696910161129742828419883573116290330090815801025507724158331469831327330009861 : Int) * (307905993177470590102604318322470550251258999236009359218276937954017710054558289392446588436024368424142666247462312255 : Int) = (2348586898815016051238161958457302655367968674576576691369039858365104912115557855485924565872886354954601695337387701 : Int) * 228434969980452808520689 * 1347893421063413018146190223166733856933114718993847564389240199062687540815164038934217136181295 := rfl
  have hBridge23 : ((q11EdgeS003G039082P03LogY ^ 2) * q11EdgeS003G039082P03LogH1) = N3.frac (2348586898815016051238161958457302655367968674576576691369039858365104912115557855485924565872886354954601695337387701) (307905993177470590102604318322470550251258999236009359218276937954017710054558289392446588436024368424142666247462312255) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (307905993177470590102604318322470550251258999236009359218276937954017710054558289392446588436024368424142666247462312255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (307905993177470590102604318322470550251258999236009359218276937954017710054558289392446588436024368424142666247462312255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 307905993177470590102604318322470550251258999236009359218276937954017710054558289392446588436024368424142666247462312255 + (2348586898815016051238161958457302655367968674576576691369039858365104912115557855485924565872886354954601695337387701 : Int) * 1) * (307905993177470590102604318322470550251258999236009359218276937954017710054558289392446588436024368424142666247462312255 : Int) = (310254580076285606153842480280927852906626967910585935909645977812382814966673847247932513001897254779097267942799699956 : Int) * 1 * 307905993177470590102604318322470550251258999236009359218276937954017710054558289392446588436024368424142666247462312255 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G039082P03LogY ^ 2) * q11EdgeS003G039082P03LogH1)) = N3.frac (310254580076285606153842480280927852906626967910585935909645977812382814966673847247932513001897254779097267942799699956) (307905993177470590102604318322470550251258999236009359218276937954017710054558289392446588436024368424142666247462312255) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (307905993177470590102604318322470550251258999236009359218276937954017710054558289392446588436024368424142666247462312255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (307905993177470590102604318322470550251258999236009359218276937954017710054558289392446588436024368424142666247462312255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (310254580076285606153842480280927852906626967910585935909645977812382814966673847247932513001897254779097267942799699956 : Int) * 307905993177470590102604318322470550251258999236009359218276937954017710054558289392446588436024368424142666247462312255 = (310254580076285606153842480280927852906626967910585935909645977812382814966673847247932513001897254779097267942799699956 : Int) * 307905993177470590102604318322470550251258999236009359218276937954017710054558289392446588436024368424142666247462312255 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G039082P03LogY ^ 2) * q11EdgeS003G039082P03LogH1)) = q11EdgeS003G039082P03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G039082P03LogY ^ 2) 0 5 q11EdgeS003G039082P03LogH1 q11EdgeS003G039082P03LogH0 q11EdgeS003G039082P03LogH1_exact hBridge32
theorem q11EdgeS003G039082P03LogP0_exact : (q11EdgeS003G039082P03LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G039082P03LogP0 := by
  have hBridge1 : q11EdgeS003G039082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G039082P03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G039082P03LogP1_exact : (q11EdgeS003G039082P03LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G039082P03LogP1 := by
  have hBridge1 : q11EdgeS003G039082P03LogP1 = N3.frac (5156260080172058899441) (228434969980452808520689) := rfl
  have hBridge2 : q11EdgeS003G039082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G039082P03LogY = N3.frac (-71807103271) (477948710617) := rfl
  have hInt4 : (477948710617 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (477948710617 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (228434969980452808520689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-71807103271 : Int) * (-71807103271 : Int) * (228434969980452808520689 : Int) = (5156260080172058899441 : Int) * 477948710617 * 477948710617 := rfl
  have hBridge8 : (q11EdgeS003G039082P03LogY * q11EdgeS003G039082P03LogY) = N3.frac (5156260080172058899441) (228434969980452808520689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G039082P03LogY ^ 2) = (q11EdgeS003G039082P03LogY * q11EdgeS003G039082P03LogY) := pow_two q11EdgeS003G039082P03LogY
  have hBridge10 : (q11EdgeS003G039082P03LogY ^ 2) = N3.frac (5156260080172058899441) (228434969980452808520689) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (228434969980452808520689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (228434969980452808520689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (5156260080172058899441 : Int) * (228434969980452808520689 : Int) = (5156260080172058899441 : Int) * 1 * 228434969980452808520689 := rfl
  have hBridge15 : (q11EdgeS003G039082P03LogP0 * (q11EdgeS003G039082P03LogY ^ 2)) = N3.frac (5156260080172058899441) (228434969980452808520689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (228434969980452808520689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (228434969980452808520689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5156260080172058899441 : Int) * 228434969980452808520689 = (5156260080172058899441 : Int) * 228434969980452808520689 := rfl
  have hBridge19 : (q11EdgeS003G039082P03LogP0 * (q11EdgeS003G039082P03LogY ^ 2)) = q11EdgeS003G039082P03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G039082P03LogY ^ 2) 0 q11EdgeS003G039082P03LogP0 q11EdgeS003G039082P03LogP1 q11EdgeS003G039082P03LogP0_exact hBridge19
theorem q11EdgeS003G039082P03LogP2_exact : (q11EdgeS003G039082P03LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G039082P03LogP2 := by
  have hBridge1 : q11EdgeS003G039082P03LogP2 = N3.frac (26587018014375967269222329495436848150112481) (52182535509970375802060764883388848560541034721) := rfl
  have hBridge2 : q11EdgeS003G039082P03LogP1 = N3.frac (5156260080172058899441) (228434969980452808520689) := rfl
  have hBridge3 : q11EdgeS003G039082P03LogY = N3.frac (-71807103271) (477948710617) := rfl
  have hInt4 : (477948710617 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (477948710617 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (228434969980452808520689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-71807103271 : Int) * (-71807103271 : Int) * (228434969980452808520689 : Int) = (5156260080172058899441 : Int) * 477948710617 * 477948710617 := rfl
  have hBridge8 : (q11EdgeS003G039082P03LogY * q11EdgeS003G039082P03LogY) = N3.frac (5156260080172058899441) (228434969980452808520689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G039082P03LogY ^ 2) = (q11EdgeS003G039082P03LogY * q11EdgeS003G039082P03LogY) := pow_two q11EdgeS003G039082P03LogY
  have hBridge10 : (q11EdgeS003G039082P03LogY ^ 2) = N3.frac (5156260080172058899441) (228434969980452808520689) := hBridge9.trans hBridge8
  have hInt11 : (228434969980452808520689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (228434969980452808520689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (52182535509970375802060764883388848560541034721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5156260080172058899441 : Int) * (5156260080172058899441 : Int) * (52182535509970375802060764883388848560541034721 : Int) = (26587018014375967269222329495436848150112481 : Int) * 228434969980452808520689 * 228434969980452808520689 := rfl
  have hBridge15 : (q11EdgeS003G039082P03LogP1 * (q11EdgeS003G039082P03LogY ^ 2)) = N3.frac (26587018014375967269222329495436848150112481) (52182535509970375802060764883388848560541034721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (52182535509970375802060764883388848560541034721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (52182535509970375802060764883388848560541034721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (26587018014375967269222329495436848150112481 : Int) * 52182535509970375802060764883388848560541034721 = (26587018014375967269222329495436848150112481 : Int) * 52182535509970375802060764883388848560541034721 := rfl
  have hBridge19 : (q11EdgeS003G039082P03LogP1 * (q11EdgeS003G039082P03LogY ^ 2)) = q11EdgeS003G039082P03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G039082P03LogY ^ 2) 1 q11EdgeS003G039082P03LogP1 q11EdgeS003G039082P03LogP2 q11EdgeS003G039082P03LogP1_exact hBridge19
theorem q11EdgeS003G039082P03LogP3_exact : (q11EdgeS003G039082P03LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G039082P03LogP3 := by
  have hBridge1 : q11EdgeS003G039082P03LogP3 = N3.frac (137089579638342199200649280266669794442373970214284670241218023121) (11920315932723995483743140146349914358418492623155630308569497395842769) := rfl
  have hBridge2 : q11EdgeS003G039082P03LogP2 = N3.frac (26587018014375967269222329495436848150112481) (52182535509970375802060764883388848560541034721) := rfl
  have hBridge3 : q11EdgeS003G039082P03LogY = N3.frac (-71807103271) (477948710617) := rfl
  have hInt4 : (477948710617 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (477948710617 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (228434969980452808520689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-71807103271 : Int) * (-71807103271 : Int) * (228434969980452808520689 : Int) = (5156260080172058899441 : Int) * 477948710617 * 477948710617 := rfl
  have hBridge8 : (q11EdgeS003G039082P03LogY * q11EdgeS003G039082P03LogY) = N3.frac (5156260080172058899441) (228434969980452808520689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G039082P03LogY ^ 2) = (q11EdgeS003G039082P03LogY * q11EdgeS003G039082P03LogY) := pow_two q11EdgeS003G039082P03LogY
  have hBridge10 : (q11EdgeS003G039082P03LogY ^ 2) = N3.frac (5156260080172058899441) (228434969980452808520689) := hBridge9.trans hBridge8
  have hInt11 : (52182535509970375802060764883388848560541034721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (228434969980452808520689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11920315932723995483743140146349914358418492623155630308569497395842769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (26587018014375967269222329495436848150112481 : Int) * (5156260080172058899441 : Int) * (11920315932723995483743140146349914358418492623155630308569497395842769 : Int) = (137089579638342199200649280266669794442373970214284670241218023121 : Int) * 52182535509970375802060764883388848560541034721 * 228434969980452808520689 := rfl
  have hBridge15 : (q11EdgeS003G039082P03LogP2 * (q11EdgeS003G039082P03LogY ^ 2)) = N3.frac (137089579638342199200649280266669794442373970214284670241218023121) (11920315932723995483743140146349914358418492623155630308569497395842769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11920315932723995483743140146349914358418492623155630308569497395842769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11920315932723995483743140146349914358418492623155630308569497395842769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (137089579638342199200649280266669794442373970214284670241218023121 : Int) * 11920315932723995483743140146349914358418492623155630308569497395842769 = (137089579638342199200649280266669794442373970214284670241218023121 : Int) * 11920315932723995483743140146349914358418492623155630308569497395842769 := rfl
  have hBridge19 : (q11EdgeS003G039082P03LogP2 * (q11EdgeS003G039082P03LogY ^ 2)) = q11EdgeS003G039082P03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G039082P03LogY ^ 2) 2 q11EdgeS003G039082P03LogP2 q11EdgeS003G039082P03LogP3 q11EdgeS003G039082P03LogP2_exact hBridge19
theorem q11EdgeS003G039082P03LogP4_exact : (q11EdgeS003G039082P03LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G039082P03LogP4 := by
  have hBridge1 : q11EdgeS003G039082P03LogP4 = N3.frac (706869526896752201315118275519972520720330726872937654531171998494110886733532951975361) (2723017012249319228578162067003502741279019634331005180584323634470075840030634422089327547841) := rfl
  have hBridge2 : q11EdgeS003G039082P03LogP3 = N3.frac (137089579638342199200649280266669794442373970214284670241218023121) (11920315932723995483743140146349914358418492623155630308569497395842769) := rfl
  have hBridge3 : q11EdgeS003G039082P03LogY = N3.frac (-71807103271) (477948710617) := rfl
  have hInt4 : (477948710617 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (477948710617 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (228434969980452808520689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-71807103271 : Int) * (-71807103271 : Int) * (228434969980452808520689 : Int) = (5156260080172058899441 : Int) * 477948710617 * 477948710617 := rfl
  have hBridge8 : (q11EdgeS003G039082P03LogY * q11EdgeS003G039082P03LogY) = N3.frac (5156260080172058899441) (228434969980452808520689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G039082P03LogY ^ 2) = (q11EdgeS003G039082P03LogY * q11EdgeS003G039082P03LogY) := pow_two q11EdgeS003G039082P03LogY
  have hBridge10 : (q11EdgeS003G039082P03LogY ^ 2) = N3.frac (5156260080172058899441) (228434969980452808520689) := hBridge9.trans hBridge8
  have hInt11 : (11920315932723995483743140146349914358418492623155630308569497395842769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (228434969980452808520689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2723017012249319228578162067003502741279019634331005180584323634470075840030634422089327547841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (137089579638342199200649280266669794442373970214284670241218023121 : Int) * (5156260080172058899441 : Int) * (2723017012249319228578162067003502741279019634331005180584323634470075840030634422089327547841 : Int) = (706869526896752201315118275519972520720330726872937654531171998494110886733532951975361 : Int) * 11920315932723995483743140146349914358418492623155630308569497395842769 * 228434969980452808520689 := rfl
  have hBridge15 : (q11EdgeS003G039082P03LogP3 * (q11EdgeS003G039082P03LogY ^ 2)) = N3.frac (706869526896752201315118275519972520720330726872937654531171998494110886733532951975361) (2723017012249319228578162067003502741279019634331005180584323634470075840030634422089327547841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2723017012249319228578162067003502741279019634331005180584323634470075840030634422089327547841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2723017012249319228578162067003502741279019634331005180584323634470075840030634422089327547841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (706869526896752201315118275519972520720330726872937654531171998494110886733532951975361 : Int) * 2723017012249319228578162067003502741279019634331005180584323634470075840030634422089327547841 = (706869526896752201315118275519972520720330726872937654531171998494110886733532951975361 : Int) * 2723017012249319228578162067003502741279019634331005180584323634470075840030634422089327547841 := rfl
  have hBridge19 : (q11EdgeS003G039082P03LogP3 * (q11EdgeS003G039082P03LogY ^ 2)) = q11EdgeS003G039082P03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G039082P03LogY ^ 2) 3 q11EdgeS003G039082P03LogP3 q11EdgeS003G039082P03LogP4 q11EdgeS003G039082P03LogP3_exact hBridge19
theorem q11EdgeS003G039082P03LogP5_exact : (q11EdgeS003G039082P03LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G039082P03LogP5 := by
  have hBridge1 : q11EdgeS003G039082P03LogP5 = N3.frac (3644803123427832850139503396337648874607926455302014333807206507734245401246290786126299355035468520608673201) (622032309449435535560816804691859697477290907547493654986418056472763050615269271499892097850554279644732659085782449) := rfl
  have hBridge2 : q11EdgeS003G039082P03LogP4 = N3.frac (706869526896752201315118275519972520720330726872937654531171998494110886733532951975361) (2723017012249319228578162067003502741279019634331005180584323634470075840030634422089327547841) := rfl
  have hBridge3 : q11EdgeS003G039082P03LogY = N3.frac (-71807103271) (477948710617) := rfl
  have hInt4 : (477948710617 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (477948710617 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (228434969980452808520689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-71807103271 : Int) * (-71807103271 : Int) * (228434969980452808520689 : Int) = (5156260080172058899441 : Int) * 477948710617 * 477948710617 := rfl
  have hBridge8 : (q11EdgeS003G039082P03LogY * q11EdgeS003G039082P03LogY) = N3.frac (5156260080172058899441) (228434969980452808520689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G039082P03LogY ^ 2) = (q11EdgeS003G039082P03LogY * q11EdgeS003G039082P03LogY) := pow_two q11EdgeS003G039082P03LogY
  have hBridge10 : (q11EdgeS003G039082P03LogY ^ 2) = N3.frac (5156260080172058899441) (228434969980452808520689) := hBridge9.trans hBridge8
  have hInt11 : (2723017012249319228578162067003502741279019634331005180584323634470075840030634422089327547841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (228434969980452808520689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (622032309449435535560816804691859697477290907547493654986418056472763050615269271499892097850554279644732659085782449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (706869526896752201315118275519972520720330726872937654531171998494110886733532951975361 : Int) * (5156260080172058899441 : Int) * (622032309449435535560816804691859697477290907547493654986418056472763050615269271499892097850554279644732659085782449 : Int) = (3644803123427832850139503396337648874607926455302014333807206507734245401246290786126299355035468520608673201 : Int) * 2723017012249319228578162067003502741279019634331005180584323634470075840030634422089327547841 * 228434969980452808520689 := rfl
  have hBridge15 : (q11EdgeS003G039082P03LogP4 * (q11EdgeS003G039082P03LogY ^ 2)) = N3.frac (3644803123427832850139503396337648874607926455302014333807206507734245401246290786126299355035468520608673201) (622032309449435535560816804691859697477290907547493654986418056472763050615269271499892097850554279644732659085782449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (622032309449435535560816804691859697477290907547493654986418056472763050615269271499892097850554279644732659085782449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (622032309449435535560816804691859697477290907547493654986418056472763050615269271499892097850554279644732659085782449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3644803123427832850139503396337648874607926455302014333807206507734245401246290786126299355035468520608673201 : Int) * 622032309449435535560816804691859697477290907547493654986418056472763050615269271499892097850554279644732659085782449 = (3644803123427832850139503396337648874607926455302014333807206507734245401246290786126299355035468520608673201 : Int) * 622032309449435535560816804691859697477290907547493654986418056472763050615269271499892097850554279644732659085782449 := rfl
  have hBridge19 : (q11EdgeS003G039082P03LogP4 * (q11EdgeS003G039082P03LogY ^ 2)) = q11EdgeS003G039082P03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G039082P03LogY ^ 2) 4 q11EdgeS003G039082P03LogP4 q11EdgeS003G039082P03LogP5 q11EdgeS003G039082P03LogP4_exact hBridge19
theorem q11EdgeS003G039082P03LogP6_exact : (q11EdgeS003G039082P03LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G039082P03LogP6 := by
  have hBridge1 : q11EdgeS003G039082P03LogP6 = N3.frac (18793552845417368100183055997142946330889914328448212889272226197691575562565198746819907444943483095564669763257844818403290580641) (142093931935953538423642970424967855054921883021433699662080776905009585863490606862863839855833854246055860363350917401957399525883769587361) := rfl
  have hBridge2 : q11EdgeS003G039082P03LogP5 = N3.frac (3644803123427832850139503396337648874607926455302014333807206507734245401246290786126299355035468520608673201) (622032309449435535560816804691859697477290907547493654986418056472763050615269271499892097850554279644732659085782449) := rfl
  have hBridge3 : q11EdgeS003G039082P03LogY = N3.frac (-71807103271) (477948710617) := rfl
  have hInt4 : (477948710617 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (477948710617 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (228434969980452808520689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-71807103271 : Int) * (-71807103271 : Int) * (228434969980452808520689 : Int) = (5156260080172058899441 : Int) * 477948710617 * 477948710617 := rfl
  have hBridge8 : (q11EdgeS003G039082P03LogY * q11EdgeS003G039082P03LogY) = N3.frac (5156260080172058899441) (228434969980452808520689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G039082P03LogY ^ 2) = (q11EdgeS003G039082P03LogY * q11EdgeS003G039082P03LogY) := pow_two q11EdgeS003G039082P03LogY
  have hBridge10 : (q11EdgeS003G039082P03LogY ^ 2) = N3.frac (5156260080172058899441) (228434969980452808520689) := hBridge9.trans hBridge8
  have hInt11 : (622032309449435535560816804691859697477290907547493654986418056472763050615269271499892097850554279644732659085782449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (228434969980452808520689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (142093931935953538423642970424967855054921883021433699662080776905009585863490606862863839855833854246055860363350917401957399525883769587361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3644803123427832850139503396337648874607926455302014333807206507734245401246290786126299355035468520608673201 : Int) * (5156260080172058899441 : Int) * (142093931935953538423642970424967855054921883021433699662080776905009585863490606862863839855833854246055860363350917401957399525883769587361 : Int) = (18793552845417368100183055997142946330889914328448212889272226197691575562565198746819907444943483095564669763257844818403290580641 : Int) * 622032309449435535560816804691859697477290907547493654986418056472763050615269271499892097850554279644732659085782449 * 228434969980452808520689 := rfl
  have hBridge15 : (q11EdgeS003G039082P03LogP5 * (q11EdgeS003G039082P03LogY ^ 2)) = N3.frac (18793552845417368100183055997142946330889914328448212889272226197691575562565198746819907444943483095564669763257844818403290580641) (142093931935953538423642970424967855054921883021433699662080776905009585863490606862863839855833854246055860363350917401957399525883769587361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (142093931935953538423642970424967855054921883021433699662080776905009585863490606862863839855833854246055860363350917401957399525883769587361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (142093931935953538423642970424967855054921883021433699662080776905009585863490606862863839855833854246055860363350917401957399525883769587361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (18793552845417368100183055997142946330889914328448212889272226197691575562565198746819907444943483095564669763257844818403290580641 : Int) * 142093931935953538423642970424967855054921883021433699662080776905009585863490606862863839855833854246055860363350917401957399525883769587361 = (18793552845417368100183055997142946330889914328448212889272226197691575562565198746819907444943483095564669763257844818403290580641 : Int) * 142093931935953538423642970424967855054921883021433699662080776905009585863490606862863839855833854246055860363350917401957399525883769587361 := rfl
  have hBridge19 : (q11EdgeS003G039082P03LogP5 * (q11EdgeS003G039082P03LogY ^ 2)) = q11EdgeS003G039082P03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G039082P03LogY ^ 2) 5 q11EdgeS003G039082P03LogP5 q11EdgeS003G039082P03LogP6 q11EdgeS003G039082P03LogP5_exact hBridge19
def q11EdgeS003G039082P03LogPositive : QI := ⟨((74459067727 : Rat) / 68719476736), ((297836270931 : Rat) / 274877906944)⟩
theorem q11EdgeS003G039082P03LogPositive_exact : logPos q11EdgeS003G039082P03LogArgument q11EdgeS003G039082P03LogK = q11EdgeS003G039082P03LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G039082P03LogArgument q11EdgeS003G039082P03LogK q11EdgeS003G039082P03LogDown q11EdgeS003G039082P03LogUp q11EdgeS003G039082P03LogY q11EdgeS003G039082P03LogH0 q11EdgeS003G039082P03LogP6 q11EdgeS003G039082P03LogPositive
    q11EdgeS003G039082P03LogDown_exact q11EdgeS003G039082P03LogUp_exact q11EdgeS003G039082P03LogY_exact q11EdgeS003G039082P03LogH0_exact q11EdgeS003G039082P03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G039082P03LogDown = N3.frac (203070803673) (274877906944) := rfl
  have hBridge5 : q11EdgeS003G039082P03LogUp = N3.frac (812283214693) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G039082P03LogY = N3.frac (-71807103271) (477948710617) := rfl
  have hBridge7 : q11EdgeS003G039082P03LogH0 = N3.frac (310254580076285606153842480280927852906626967910585935909645977812382814966673847247932513001897254779097267942799699956) (307905993177470590102604318322470550251258999236009359218276937954017710054558289392446588436024368424142666247462312255) := rfl
  have hBridge8 : q11EdgeS003G039082P03LogP6 = N3.frac (18793552845417368100183055997142946330889914328448212889272226197691575562565198746819907444943483095564669763257844818403290580641) (142093931935953538423642970424967855054921883021433699662080776905009585863490606862863839855833854246055860363350917401957399525883769587361) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (203070803673 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 203070803672 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G039082P03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (477948710617 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 477948710616 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-71807103271 : Int) * 1 < (0 : Int) * 477948710617 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 71807103270 rfl
  have hBridge16 : q11EdgeS003G039082P03LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G039082P03LogY) = N3.frac (71807103271) (477948710617) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-71807103271) (477948710617))
  have hInt18 : (477948710617 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (307905993177470590102604318322470550251258999236009359218276937954017710054558289392446588436024368424142666247462312255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (147163272430418867392977855675961027910543744065768461314919845555549674555359091138588995242038309481910755506631177990578687711335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-71807103271 : Int) * (310254580076285606153842480280927852906626967910585935909645977812382814966673847247932513001897254779097267942799699956 : Int) * (147163272430418867392977855675961027910543744065768461314919845555549674555359091138588995242038309481910755506631177990578687711335 : Int) = (-22278482671838579579179800094999367425366460205029047393984136053823547456897633372707169102365786392854035811322575775608306156076 : Int) * 477948710617 * 307905993177470590102604318322470550251258999236009359218276937954017710054558289392446588436024368424142666247462312255 := rfl
  have hBridge22 : (q11EdgeS003G039082P03LogY * q11EdgeS003G039082P03LogH0) = N3.frac (-22278482671838579579179800094999367425366460205029047393984136053823547456897633372707169102365786392854035811322575775608306156076) (147163272430418867392977855675961027910543744065768461314919845555549674555359091138588995242038309481910755506631177990578687711335) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (147163272430418867392977855675961027910543744065768461314919845555549674555359091138588995242038309481910755506631177990578687711335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (147163272430418867392977855675961027910543744065768461314919845555549674555359091138588995242038309481910755506631177990578687711335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-22278482671838579579179800094999367425366460205029047393984136053823547456897633372707169102365786392854035811322575775608306156076 : Int) * (147163272430418867392977855675961027910543744065768461314919845555549674555359091138588995242038309481910755506631177990578687711335 : Int) = (-44556965343677159158359600189998734850732920410058094787968272107647094913795266745414338204731572785708071622645151551216612312152 : Int) * 1 * 147163272430418867392977855675961027910543744065768461314919845555549674555359091138588995242038309481910755506631177990578687711335 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G039082P03LogY * q11EdgeS003G039082P03LogH0)) = N3.frac (-44556965343677159158359600189998734850732920410058094787968272107647094913795266745414338204731572785708071622645151551216612312152) (147163272430418867392977855675961027910543744065768461314919845555549674555359091138588995242038309481910755506631177990578687711335) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (477948710617 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (142093931935953538423642970424967855054921883021433699662080776905009585863490606862863839855833854246055860363350917401957399525883769587361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (67913611555288752313998924422569250867172059709751940928243535929050963451480486124996623599129365802279909118420168093769606615358474791686708089711737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (71807103271 : Int) * (18793552845417368100183055997142946330889914328448212889272226197691575562565198746819907444943483095564669763257844818403290580641 : Int) * (67913611555288752313998924422569250867172059709751940928243535929050963451480486124996623599129365802279909118420168093769606615358474791686708089711737 : Int) = (1349510589999880850266865775991219428131422615515223436115364034609710628227819148083536876737718437401655003749267184275977328050309840376711 : Int) * 477948710617 * 142093931935953538423642970424967855054921883021433699662080776905009585863490606862863839855833854246055860363350917401957399525883769587361 := rfl
  have hBridge32 : ((-q11EdgeS003G039082P03LogY) * q11EdgeS003G039082P03LogP6) = N3.frac (1349510589999880850266865775991219428131422615515223436115364034609710628227819148083536876737718437401655003749267184275977328050309840376711) (67913611555288752313998924422569250867172059709751940928243535929050963451480486124996623599129365802279909118420168093769606615358474791686708089711737) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (477948710617 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (477948710617 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (228434969980452808520689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-71807103271 : Int) * (-71807103271 : Int) * (228434969980452808520689 : Int) = (5156260080172058899441 : Int) * 477948710617 * 477948710617 := rfl
  have hBridge37 : (q11EdgeS003G039082P03LogY * q11EdgeS003G039082P03LogY) = N3.frac (5156260080172058899441) (228434969980452808520689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G039082P03LogY ^ 2) = (q11EdgeS003G039082P03LogY * q11EdgeS003G039082P03LogY) := pow_two q11EdgeS003G039082P03LogY
  have hBridge39 : (q11EdgeS003G039082P03LogY ^ 2) = N3.frac (5156260080172058899441) (228434969980452808520689) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (228434969980452808520689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (228434969980452808520689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 228434969980452808520689 - (5156260080172058899441 : Int) * 1) * (228434969980452808520689 : Int) = (223278709900280749621248 : Int) * 1 * 228434969980452808520689 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G039082P03LogY ^ 2)) = N3.frac (223278709900280749621248) (228434969980452808520689) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (67913611555288752313998924422569250867172059709751940928243535929050963451480486124996623599129365802279909118420168093769606615358474791686708089711737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (228434969980452808520689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (66380657803974703557817632872831398837777731410353245873688002183164863852074006521083918568940089618160230315009056502160622182212415044452117521629184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (223278709900280749621248 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1349510589999880850266865775991219428131422615515223436115364034609710628227819148083536876737718437401655003749267184275977328050309840376711 : Int) * 228434969980452808520689 * (66380657803974703557817632872831398837777731410353245873688002183164863852074006521083918568940089618160230315009056502160622182212415044452117521629184 : Int) = (1349510589999880850266865775991219428131422615515223436115364034609710628227819148083536876737718437401655003749267184275977328050309840376711 : Int) * 67913611555288752313998924422569250867172059709751940928243535929050963451480486124996623599129365802279909118420168093769606615358474791686708089711737 * (223278709900280749621248 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G039082P03LogY) * q11EdgeS003G039082P03LogP6) / ((1 : Rat) - (q11EdgeS003G039082P03LogY ^ 2))) = N3.frac (1349510589999880850266865775991219428131422615515223436115364034609710628227819148083536876737718437401655003749267184275977328050309840376711) (66380657803974703557817632872831398837777731410353245873688002183164863852074006521083918568940089618160230315009056502160622182212415044452117521629184) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (66380657803974703557817632872831398837777731410353245873688002183164863852074006521083918568940089618160230315009056502160622182212415044452117521629184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (33190328901987351778908816436415699418888865705176622936844001091582431926037003260541959284470044809080115157504528251080311091106207522226058760814592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (1349510589999880850266865775991219428131422615515223436115364034609710628227819148083536876737718437401655003749267184275977328050309840376711 : Int) * (33190328901987351778908816436415699418888865705176622936844001091582431926037003260541959284470044809080115157504528251080311091106207522226058760814592 : Int) = (1349510589999880850266865775991219428131422615515223436115364034609710628227819148083536876737718437401655003749267184275977328050309840376711 : Int) * 1 * 66380657803974703557817632872831398837777731410353245873688002183164863852074006521083918568940089618160230315009056502160622182212415044452117521629184 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G039082P03LogY) * q11EdgeS003G039082P03LogP6) / ((1 : Rat) - (q11EdgeS003G039082P03LogY ^ 2)))) = N3.frac (1349510589999880850266865775991219428131422615515223436115364034609710628227819148083536876737718437401655003749267184275977328050309840376711) (33190328901987351778908816436415699418888865705176622936844001091582431926037003260541959284470044809080115157504528251080311091106207522226058760814592) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS003G039082P03LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS003G039082P03LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS003G039082P03LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G039082P03LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((812283214693 : Int) * 274877906944 - (203070803673 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge71 : (q11EdgeS003G039082P03LogUp - q11EdgeS003G039082P03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (812283214692 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (203070803673 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 274877906944 * (812283214692 : Int) = (1 : Int) * 1099511627776 * (203070803673 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G039082P03LogUp - q11EdgeS003G039082P03LogDown) / q11EdgeS003G039082P03LogDown) = N3.frac (1) (812283214692) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (147163272430418867392977855675961027910543744065768461314919845555549674555359091138588995242038309481910755506631177990578687711335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (33190328901987351778908816436415699418888865705176622936844001091582431926037003260541959284470044809080115157504528251080311091106207522226058760814592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (5476404268827913043519954712008590404116662841354142784579260180111101267796105537989423281937557393498219000988247161428251330032524241167299695534407680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-44556965343677159158359600189998734850732920410058094787968272107647094913795266745414338204731572785708071622645151551216612312152 : Int) * 33190328901987351778908816436415699418888865705176622936844001091582431926037003260541959284470044809080115157504528251080311091106207522226058760814592 - (1349510589999880850266865775991219428131422615515223436115364034609710628227819148083536876737718437401655003749267184275977328050309840376711 : Int) * 147163272430418867392977855675961027910543744065768461314919845555549674555359091138588995242038309481910755506631177990578687711335) * (5476404268827913043519954712008590404116662841354142784579260180111101267796105537989423281937557393498219000988247161428251330032524241167299695534407680 : Int) = (-1658103623390628509036596832842034598423574937685700203814978296507201041060055886361586943377739893408832601381623733822159594669479971842474844920124931 : Int) * 147163272430418867392977855675961027910543744065768461314919845555549674555359091138588995242038309481910755506631177990578687711335 * 33190328901987351778908816436415699418888865705176622936844001091582431926037003260541959284470044809080115157504528251080311091106207522226058760814592 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G039082P03LogY * q11EdgeS003G039082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS003G039082P03LogY) * q11EdgeS003G039082P03LogP6) / ((1 : Rat) - (q11EdgeS003G039082P03LogY ^ 2))))) = N3.frac (-1658103623390628509036596832842034598423574937685700203814978296507201041060055886361586943377739893408832601381623733822159594669479971842474844920124931) (5476404268827913043519954712008590404116662841354142784579260180111101267796105537989423281937557393498219000988247161428251330032524241167299695534407680) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G039082P03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (5476404268827913043519954712008590404116662841354142784579260180111101267796105537989423281937557393498219000988247161428251330032524241167299695534407680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (522270609743872932769771071625575104152361187110342291315008180628881575374231866644804313844447841024228954409432140486550457957508491627435655168000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-1658103623390628509036596832842034598423574937685700203814978296507201041060055886361586943377739893408832601381623733822159594669479971842474844920124931 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 5476404268827913043519954712008590404116662841354142784579260180111101267796105537989423281937557393498219000988247161428251330032524241167299695534407680) * (522270609743872932769771071625575104152361187110342291315008180628881575374231866644804313844447841024228954409432140486550457957508491627435655168000000000000000000000 : Int) = (565891717309799663483467270472641087189906129846130980645844344494387288599114451273282897787011673806177852028306031937162412642472770455516784784020913723130455312237 : Int) * 5476404268827913043519954712008590404116662841354142784579260180111101267796105537989423281937557393498219000988247161428251330032524241167299695534407680 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G039082P03LogY * q11EdgeS003G039082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS003G039082P03LogY) * q11EdgeS003G039082P03LogP6) / ((1 : Rat) - (q11EdgeS003G039082P03LogY ^ 2))))) + ((q11EdgeS003G039082P03LogK : Rat) * L2.lo)) = N3.frac (565891717309799663483467270472641087189906129846130980645844344494387288599114451273282897787011673806177852028306031937162412642472770455516784784020913723130455312237) (522270609743872932769771071625575104152361187110342291315008180628881575374231866644804313844447841024228954409432140486550457957508491627435655168000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (147163272430418867392977855675961027910543744065768461314919845555549674555359091138588995242038309481910755506631177990578687711335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (33190328901987351778908816436415699418888865705176622936844001091582431926037003260541959284470044809080115157504528251080311091106207522226058760814592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (5476404268827913043519954712008590404116662841354142784579260180111101267796105537989423281937557393498219000988247161428251330032524241167299695534407680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-44556965343677159158359600189998734850732920410058094787968272107647094913795266745414338204731572785708071622645151551216612312152 : Int) * 33190328901987351778908816436415699418888865705176622936844001091582431926037003260541959284470044809080115157504528251080311091106207522226058760814592 + (1349510589999880850266865775991219428131422615515223436115364034609710628227819148083536876737718437401655003749267184275977328050309840376711 : Int) * 147163272430418867392977855675961027910543744065768461314919845555549674555359091138588995242038309481910755506631177990578687711335) * (5476404268827913043519954712008590404116662841354142784579260180111101267796105537989423281937557393498219000988247161428251330032524241167299695534407680 : Int) = (-1658103622945290014336636152253968892346472526402330740694954562589130909638851379046406624510172724085385517039077582584901423858407453585872597595810301 : Int) * 147163272430418867392977855675961027910543744065768461314919845555549674555359091138588995242038309481910755506631177990578687711335 * 33190328901987351778908816436415699418888865705176622936844001091582431926037003260541959284470044809080115157504528251080311091106207522226058760814592 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G039082P03LogY * q11EdgeS003G039082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS003G039082P03LogY) * q11EdgeS003G039082P03LogP6) / ((1 : Rat) - (q11EdgeS003G039082P03LogY ^ 2))))) = N3.frac (-1658103622945290014336636152253968892346472526402330740694954562589130909638851379046406624510172724085385517039077582584901423858407453585872597595810301) (5476404268827913043519954712008590404116662841354142784579260180111101267796105537989423281937557393498219000988247161428251330032524241167299695534407680) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (5476404268827913043519954712008590404116662841354142784579260180111101267796105537989423281937557393498219000988247161428251330032524241167299695534407680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (812283214692 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (5476404268827913043519954712008590404116662841354142784579260180111101267796105537989423281937557393498219000988247161428251330032524241167299695534407680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-1658103622945290014336636152253968892346472526402330740694954562589130909638851379046406624510172724085385517039077582584901423858407453585872597595810301 : Int) * 812283214692 + (1 : Int) * 5476404268827913043519954712008590404116662841354142784579260180111101267796105537989423281937557393498219000988247161428251330032524241167299695534407680) * (5476404268827913043519954712008590404116662841354142784579260180111101267796105537989423281937557393498219000988247161428251330032524241167299695534407680 : Int) = (-1658103622938548025619185619229604085197880946794369902355329286701602142774611839808873711038423143945118272840635626334324007105303555347634934518475261 : Int) * 5476404268827913043519954712008590404116662841354142784579260180111101267796105537989423281937557393498219000988247161428251330032524241167299695534407680 * 812283214692 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G039082P03LogY * q11EdgeS003G039082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS003G039082P03LogY) * q11EdgeS003G039082P03LogP6) / ((1 : Rat) - (q11EdgeS003G039082P03LogY ^ 2))))) + ((q11EdgeS003G039082P03LogUp - q11EdgeS003G039082P03LogDown) / q11EdgeS003G039082P03LogDown)) = N3.frac (-1658103622938548025619185619229604085197880946794369902355329286701602142774611839808873711038423143945118272840635626334324007105303555347634934518475261) (5476404268827913043519954712008590404116662841354142784579260180111101267796105537989423281937557393498219000988247161428251330032524241167299695534407680) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G039082P03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (5476404268827913043519954712008590404116662841354142784579260180111101267796105537989423281937557393498219000988247161428251330032524241167299695534407680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (522270609743872932769771071625575104152361187110342291315008180628881575374231866644804313844447841024228954409432140486550457957508491627435655168000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-1658103622938548025619185619229604085197880946794369902355329286701602142774611839808873711038423143945118272840635626334324007105303555347634934518475261 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 5476404268827913043519954712008590404116662841354142784579260180111101267796105537989423281937557393498219000988247161428251330032524241167299695534407680) * (522270609743872932769771071625575104152361187110342291315008180628881575374231866644804313844447841024228954409432140486550457957508491627435655168000000000000000000000 : Int) = (565891717352913418082882479494217619488254928628035914791569817468049396434369365262629920308498810698467316512030933353448120647057360491689309528218255497339916466323 : Int) * 5476404268827913043519954712008590404116662841354142784579260180111101267796105537989423281937557393498219000988247161428251330032524241167299695534407680 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G039082P03LogY * q11EdgeS003G039082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS003G039082P03LogY) * q11EdgeS003G039082P03LogP6) / ((1 : Rat) - (q11EdgeS003G039082P03LogY ^ 2))))) + ((q11EdgeS003G039082P03LogUp - q11EdgeS003G039082P03LogDown) / q11EdgeS003G039082P03LogDown)) + ((q11EdgeS003G039082P03LogK : Rat) * L2.hi)) = N3.frac (565891717352913418082882479494217619488254928628035914791569817468049396434369365262629920308498810698467316512030933353448120647057360491689309528218255497339916466323) (522270609743872932769771071625575104152361187110342291315008180628881575374231866644804313844447841024228954409432140486550457957508491627435655168000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (522270609743872932769771071625575104152361187110342291315008180628881575374231866644804313844447841024228954409432140486550457957508491627435655168000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1191345083632 : Int) * 522270609743872932769771071625575104152361187110342291315008180628881575374231866644804313844447841024228954409432140486550457957508491627435655168000000000000000000000 ≤ (565891717309799663483467270472641087189906129846130980645844344494387288599114451273282897787011673806177852028306031937162412642472770455516784784020913723130455312237 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 403930482980094294528228003500181535518353486790538776868388614537242165898448249851345013473067379381179825530658364432783497064158645349030431970023502757730201894912 rfl
  have hInt115 : (565891717309799663483467270472641087189906129846130980645844344494387288599114451273282897787011673806177852028306031937162412642472770455516784784020913723130455312237 : Int) * 1099511627776 < ((1191345083632 : Int)+1) * 522270609743872932769771071625575104152361187110342291315008180628881575374231866644804313844447841024228954409432140486550457957508491627435655168000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 118340126763778638241543068125393568634007700319803514446619566091639409475783616793459300371380461643049128878773776053766960893349846278405223197976497242269798105087 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G039082P03LogY * q11EdgeS003G039082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS003G039082P03LogY) * q11EdgeS003G039082P03LogP6) / ((1 : Rat) - (q11EdgeS003G039082P03LogY ^ 2))))) + ((q11EdgeS003G039082P03LogK : Rat) * L2.lo))) = N3.frac (1191345083632) 1099511627776 := root129_rdn_cert (1191345083632 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (522270609743872932769771071625575104152361187110342291315008180628881575374231866644804313844447841024228954409432140486550457957508491627435655168000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1191345083724 : Int)-1) * 522270609743872932769771071625575104152361187110342291315008180628881575374231866644804313844447841024228954409432140486550457957508491627435655168000000000000000000000 < (565891717352913418082882479494217619488254928628035914791569817468049396434369365262629920308498810698467316512030933353448120647057360491689309528218255497339916466323 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 281379495425680701483953818691773283360065616402089048901363539061392927173167041113406274315244924052050790277760184162127284288569309512443076415271991866667615387647 rfl
  have hInt119 : (565891717352913418082882479494217619488254928628035914791569817468049396434369365262629920308498810698467316512030933353448120647057360491689309528218255497339916466323 : Int) * 1099511627776 ≤ (1191345083724 : Int) * 522270609743872932769771071625575104152361187110342291315008180628881575374231866644804313844447841024228954409432140486550457957508491627435655168000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 240891114318192231285817252933801820792295570708253242413644641567488648201064825531398039529202916972178164131671956324423173668939182114992578752728008133332384612352 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G039082P03LogY * q11EdgeS003G039082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS003G039082P03LogY) * q11EdgeS003G039082P03LogP6) / ((1 : Rat) - (q11EdgeS003G039082P03LogY ^ 2))))) + ((q11EdgeS003G039082P03LogUp - q11EdgeS003G039082P03LogDown) / q11EdgeS003G039082P03LogDown)) + ((q11EdgeS003G039082P03LogK : Rat) * L2.hi))) = N3.frac (1191345083724) 1099511627776 := root129_rup_cert (1191345083724 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G039082P03LogPositive.lo = N3.frac (74459067727) (68719476736) := rfl
  have hBridge122 : q11EdgeS003G039082P03LogPositive.hi = N3.frac (297836270931) (274877906944) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1191345083632 : Int) * 68719476736 = (74459067727 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G039082P03LogY * q11EdgeS003G039082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS003G039082P03LogY) * q11EdgeS003G039082P03LogP6) / ((1 : Rat) - (q11EdgeS003G039082P03LogY ^ 2))))) + ((q11EdgeS003G039082P03LogK : Rat) * L2.lo))) = q11EdgeS003G039082P03LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1191345083724 : Int) * 274877906944 = (297836270931 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G039082P03LogY * q11EdgeS003G039082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS003G039082P03LogY) * q11EdgeS003G039082P03LogP6) / ((1 : Rat) - (q11EdgeS003G039082P03LogY ^ 2))))) + ((q11EdgeS003G039082P03LogUp - q11EdgeS003G039082P03LogDown) / q11EdgeS003G039082P03LogDown)) + ((q11EdgeS003G039082P03LogK : Rat) * L2.hi))) = q11EdgeS003G039082P03LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G039082P03LogValue : QI := ⟨((74459067727 : Rat) / 68719476736), ((297836270931 : Rat) / 274877906944)⟩
theorem q11EdgeS003G039082P03LogValue_exact : logI q11EdgeS003G039082P03LogArgument = q11EdgeS003G039082P03LogValue := by
  refine q11LogI082_exact q11EdgeS003G039082P03LogArgument q11EdgeS003G039082P03LogK q11EdgeS003G039082P03LogPositive q11EdgeS003G039082P03LogValue q11EdgeS003G039082P03LogK_exact q11EdgeS003G039082P03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G039082P03LogArgument = N3.frac (5198983654937075541682133989554455310603841) (1759344178798892759133748032989481376562500) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1759344178798892759133748032989481376562500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1759344178798892759133748032989481376562499 rfl
  have hInt7 : (0 : Int) * 1759344178798892759133748032989481376562500 < (5198983654937075541682133989554455310603841 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5198983654937075541682133989554455310603840 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G039082P03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G039082P03LogPositive.lo = N3.frac (74459067727) (68719476736) := rfl
  have hBridge10 : q11EdgeS003G039082P03LogPositive.hi = N3.frac (297836270931) (274877906944) := rfl
  have hBridge11 : q11EdgeS003G039082P03LogValue.lo = N3.frac (74459067727) (68719476736) := rfl
  have hBridge12 : q11EdgeS003G039082P03LogValue.hi = N3.frac (297836270931) (274877906944) := rfl
  have hInt13 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (74459067727 : Int) * 68719476736 = (74459067727 : Int) * 68719476736 := rfl
  have hBridge16 : q11EdgeS003G039082P03LogPositive.lo = q11EdgeS003G039082P03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (297836270931 : Int) * 274877906944 = (297836270931 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS003G039082P03LogPositive.hi = q11EdgeS003G039082P03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G039082P03AtanMagnitude : Rat := ((2167522610528060397279 : Rat) / 707693003912500000000)
def q11EdgeS003G039082P03AtanReduced : Rat := ((707693003912500000000 : Rat) / 2167522610528060397279)
def q11EdgeS003G039082P03AtanRatio : Rat := ((663249405121939602721 : Rat) / 9377783446024741589116)
def q11EdgeS003G039082P03AtanDown : Rat := ((77763624767 : Rat) / 1099511627776)
def q11EdgeS003G039082P03AtanUp : Rat := ((1215056637 : Rat) / 17179869184)
def q11EdgeS003G039082P03AtanIndex : Nat := 1
theorem q11EdgeS003G039082P03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G039082P03AtanArgument = q11EdgeS003G039082P03AtanMagnitude := by
  have hBridge1 : q11EdgeS003G039082P03AtanArgument = N3.frac (2167522610528060397279) (707693003912500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (707693003912500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 707693003912499999999 rfl
  have hInt5 : (0 : Int) * 707693003912500000000 ≤ (2167522610528060397279 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2167522610528060397279 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G039082P03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G039082P03AtanMagnitude = N3.frac (2167522610528060397279) (707693003912500000000) := rfl
  have hInt8 : (707693003912500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (707693003912500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2167522610528060397279 : Int) * 707693003912500000000 = (2167522610528060397279 : Int) * 707693003912500000000 := rfl
  have hBridge11 : q11EdgeS003G039082P03AtanArgument = q11EdgeS003G039082P03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G039082P03AtanReduced_exact : q11AtanPArg082 q11EdgeS003G039082P03AtanMagnitude = q11EdgeS003G039082P03AtanReduced := by
  have hBridge1 : q11EdgeS003G039082P03AtanMagnitude = N3.frac (2167522610528060397279) (707693003912500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (707693003912500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 707693003912499999999 rfl
  have hInt5 : (1 : Int) * 707693003912500000000 < (2167522610528060397279 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1459829606615560397278 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G039082P03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (707693003912500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2167522610528060397279 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2167522610528060397279 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 707693003912500000000 * (2167522610528060397279 : Int) = (707693003912500000000 : Int) * 1 * (2167522610528060397279 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G039082P03AtanMagnitude) = N3.frac (707693003912500000000) (2167522610528060397279) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G039082P03AtanReduced = N3.frac (707693003912500000000) (2167522610528060397279) := rfl
  have hInt14 : (2167522610528060397279 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2167522610528060397279 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (707693003912500000000 : Int) * 2167522610528060397279 = (707693003912500000000 : Int) * 2167522610528060397279 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G039082P03AtanMagnitude) = q11EdgeS003G039082P03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G039082P03AtanIndex_exact : atIdx q11EdgeS003G039082P03AtanReduced = q11EdgeS003G039082P03AtanIndex := by
  have hBridge1 : q11EdgeS003G039082P03AtanReduced = N3.frac (707693003912500000000) (2167522610528060397279) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (2167522610528060397279 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2167522610528060397278 rfl
  have hInt12 : (1 : Int) * 2167522610528060397279 ≤ (707693003912500000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3494021420771939602721 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G039082P03AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (2167522610528060397279 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2167522610528060397278 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (707693003912500000000 : Int) * 8 < (3 : Int) * 2167522610528060397279 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 841023800284181191836 rfl
  have hBridge25 : q11EdgeS003G039082P03AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS003G039082P03AtanIndex]
theorem q11EdgeS003G039082P03AtanRatio_exact : (q11EdgeS003G039082P03AtanReduced - (q11EdgeS003G039082P03AtanIndex : Rat) / 4) / (1 + q11EdgeS003G039082P03AtanReduced * ((q11EdgeS003G039082P03AtanIndex : Rat) / 4)) = q11EdgeS003G039082P03AtanRatio := by
  have hBridge1 : q11EdgeS003G039082P03AtanReduced = N3.frac (707693003912500000000) (2167522610528060397279) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS003G039082P03AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS003G039082P03AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS003G039082P03AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G039082P03AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (2167522610528060397279 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8670090442112241589116 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((707693003912500000000 : Int) * 4 - (1 : Int) * 2167522610528060397279) * (8670090442112241589116 : Int) = (663249405121939602721 : Int) * 2167522610528060397279 * 4 := rfl
  have hBridge16 : (q11EdgeS003G039082P03AtanReduced - ((q11EdgeS003G039082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (663249405121939602721) (8670090442112241589116) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (2167522610528060397279 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2167522610528060397279 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (707693003912500000000 : Int) * (1 : Int) * (2167522610528060397279 : Int) = (176923250978125000000 : Int) * 2167522610528060397279 * 4 := rfl
  have hBridge22 : (q11EdgeS003G039082P03AtanReduced * ((q11EdgeS003G039082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (176923250978125000000) (2167522610528060397279) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2167522610528060397279 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2167522610528060397279 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 2167522610528060397279 + (176923250978125000000 : Int) * 1) * (2167522610528060397279 : Int) = (2344445861506185397279 : Int) * 1 * 2167522610528060397279 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G039082P03AtanReduced * ((q11EdgeS003G039082P03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (2344445861506185397279) (2167522610528060397279) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (8670090442112241589116 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2167522610528060397279 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9377783446024741589116 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2344445861506185397279 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (663249405121939602721 : Int) * 2167522610528060397279 * (9377783446024741589116 : Int) = (663249405121939602721 : Int) * 8670090442112241589116 * (2344445861506185397279 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G039082P03AtanReduced - ((q11EdgeS003G039082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G039082P03AtanReduced * ((q11EdgeS003G039082P03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (663249405121939602721) (9377783446024741589116) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G039082P03AtanRatio = N3.frac (663249405121939602721) (9377783446024741589116) := rfl
  have hInt35 : (9377783446024741589116 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (9377783446024741589116 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (663249405121939602721 : Int) * 9377783446024741589116 = (663249405121939602721 : Int) * 9377783446024741589116 := rfl
  have hBridge38 : ((q11EdgeS003G039082P03AtanReduced - ((q11EdgeS003G039082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G039082P03AtanReduced * ((q11EdgeS003G039082P03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G039082P03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G039082P03AtanDown_exact : rdn q11EdgeS003G039082P03AtanRatio = q11EdgeS003G039082P03AtanDown := by
  have hBridge1 : q11EdgeS003G039082P03AtanRatio = N3.frac (663249405121939602721) (9377783446024741589116) := rfl
  have hInt2 : 0 < (9377783446024741589116 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (77763624767 : Int) * 9377783446024741589116 ≤ (663249405121939602721 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4235281623969553542524 rfl
  have hInt4 : (663249405121939602721 : Int) * 1099511627776 < ((77763624767 : Int)+1) * 9377783446024741589116 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5142501822055188046591 rfl
  have hBridge5 : (rdn q11EdgeS003G039082P03AtanRatio) = N3.frac (77763624767) 1099511627776 := root129_rdn_cert (77763624767 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G039082P03AtanDown = N3.frac (77763624767) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (77763624767 : Int) * 1099511627776 = (77763624767 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G039082P03AtanRatio) = q11EdgeS003G039082P03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G039082P03AtanUp_exact : rup q11EdgeS003G039082P03AtanRatio = q11EdgeS003G039082P03AtanUp := by
  have hBridge1 : q11EdgeS003G039082P03AtanRatio = N3.frac (663249405121939602721) (9377783446024741589116) := rfl
  have hInt2 : 0 < (9377783446024741589116 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((77763624768 : Int)-1) * 9377783446024741589116 < (663249405121939602721 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4235281623969553542523 rfl
  have hInt4 : (663249405121939602721 : Int) * 1099511627776 ≤ (77763624768 : Int) * 9377783446024741589116 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5142501822055188046592 rfl
  have hBridge5 : (rup q11EdgeS003G039082P03AtanRatio) = N3.frac (77763624768) 1099511627776 := root129_rup_cert (77763624768 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G039082P03AtanUp = N3.frac (1215056637) (17179869184) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (77763624768 : Int) * 17179869184 = (1215056637 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G039082P03AtanRatio) = q11EdgeS003G039082P03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G039082P03AtanH0 : Rat := ((8932621653893050400172443643759222379858857805839029405416724024061425634130108581468308381733350503295203121673633425511493 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS003G039082P03AtanH1 : Rat := ((2459687059046597940863576203764999586080541749932146135014266688711877709078633743026867459530859323 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS003G039082P03AtanH2 : Rat := ((1220067173615141806411814573175698802482768917328001624716261345997075391813 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS003G039082P03AtanH3 : Rat := ((144128050193729378425219687501117470956248181529919 : Rat) / (693 * 2 ^ 160))
def q11EdgeS003G039082P03AtanH4 : Rat := ((13243759383728795939529335 : Rat) / (99 * 2 ^ 80))
def q11EdgeS003G039082P03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G039082P03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G039082P03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G039082P03AtanP1 : Rat := ((6047181336902775804289 : Rat) / (1 * 2 ^ 80))
def q11EdgeS003G039082P03AtanP2 : Rat := ((36568402121385242885392663253017650830795521 : Rat) / (1 * 2 ^ 160))
def q11EdgeS003G039082P03AtanP3 : Rat := ((221135758828796715879070436707657360400374313458680851520473789569 : Rat) / (1 * 2 ^ 240))
def q11EdgeS003G039082P03AtanP4 : Rat := ((1337248033711332732135734865719724509256606878461627112384513125259207398112497713661441 : Rat) / (1 * 2 ^ 320))
def q11EdgeS003G039082P03AtanP5 : Rat := ((8086581352269105278624735491532714099556496058818010966393487313921046569302575762829807382018557021821720449 : Rat) / (1 * 2 ^ 400))
def q11EdgeS003G039082P03AtanP6 : Rat := ((48901023832787744674561750965410275759440418565024040284312108217561228450949957732557130757105677097936804910300652066315693205761 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS003G039082P03AtanH6_exact : hsum (-q11EdgeS003G039082P03AtanDown ^ 2) 6 0 = q11EdgeS003G039082P03AtanH6 := by
  have hBridge1 : q11EdgeS003G039082P03AtanDown = N3.frac (77763624767) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (77763624767 : Int) * (77763624767 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6047181336902775804289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G039082P03AtanDown * q11EdgeS003G039082P03AtanDown) = N3.frac (6047181336902775804289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G039082P03AtanDown ^ 2) = (q11EdgeS003G039082P03AtanDown * q11EdgeS003G039082P03AtanDown) := pow_two q11EdgeS003G039082P03AtanDown
  have hBridge8 : (q11EdgeS003G039082P03AtanDown ^ 2) = N3.frac (6047181336902775804289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G039082P03AtanDown ^ 2)) = N3.frac (-6047181336902775804289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6047181336902775804289) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G039082P03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G039082P03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G039082P03AtanH5_exact : hsum (-q11EdgeS003G039082P03AtanDown ^ 2) 5 1 = q11EdgeS003G039082P03AtanH5 := by
  have hBridge1 : q11EdgeS003G039082P03AtanDown = N3.frac (77763624767) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (77763624767 : Int) * (77763624767 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6047181336902775804289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G039082P03AtanDown * q11EdgeS003G039082P03AtanDown) = N3.frac (6047181336902775804289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G039082P03AtanDown ^ 2) = (q11EdgeS003G039082P03AtanDown * q11EdgeS003G039082P03AtanDown) := pow_two q11EdgeS003G039082P03AtanDown
  have hBridge8 : (q11EdgeS003G039082P03AtanDown ^ 2) = N3.frac (6047181336902775804289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G039082P03AtanDown ^ 2)) = N3.frac (-6047181336902775804289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6047181336902775804289) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G039082P03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G039082P03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-6047181336902775804289 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G039082P03AtanDown ^ 2)) * q11EdgeS003G039082P03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G039082P03AtanDown ^ 2)) * q11EdgeS003G039082P03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G039082P03AtanDown ^ 2)) * q11EdgeS003G039082P03AtanH6)) = q11EdgeS003G039082P03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G039082P03AtanDown ^ 2) 5 0 q11EdgeS003G039082P03AtanH6 q11EdgeS003G039082P03AtanH5 q11EdgeS003G039082P03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_22acc1aace0169dc : q11EdgeS003G039082P03AtanH4 = N3.frac (13243759383728795939529335) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G039082P03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G039082P03AtanH4_exact : hsum (-q11EdgeS003G039082P03AtanDown ^ 2) 4 2 = q11EdgeS003G039082P03AtanH4 := by
  have hBridge1 : q11EdgeS003G039082P03AtanDown = N3.frac (77763624767) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (77763624767 : Int) * (77763624767 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6047181336902775804289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G039082P03AtanDown * q11EdgeS003G039082P03AtanDown) = N3.frac (6047181336902775804289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G039082P03AtanDown ^ 2) = (q11EdgeS003G039082P03AtanDown * q11EdgeS003G039082P03AtanDown) := pow_two q11EdgeS003G039082P03AtanDown
  have hBridge8 : (q11EdgeS003G039082P03AtanDown ^ 2) = N3.frac (6047181336902775804289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G039082P03AtanDown ^ 2)) = N3.frac (-6047181336902775804289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6047181336902775804289) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G039082P03AtanH4 = N3.frac (13243759383728795939529335) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_22acc1aace0169dc
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G039082P03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-6047181336902775804289 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-6047181336902775804289 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G039082P03AtanDown ^ 2)) * q11EdgeS003G039082P03AtanH5) = N3.frac (-6047181336902775804289) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-6047181336902775804289 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13243759383728795939529335 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G039082P03AtanDown ^ 2)) * q11EdgeS003G039082P03AtanH5)) = N3.frac (13243759383728795939529335) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13243759383728795939529335 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13243759383728795939529335 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G039082P03AtanDown ^ 2)) * q11EdgeS003G039082P03AtanH5)) = q11EdgeS003G039082P03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G039082P03AtanDown ^ 2) 4 1 q11EdgeS003G039082P03AtanH5 q11EdgeS003G039082P03AtanH4 q11EdgeS003G039082P03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_137148dd1d151882 : q11EdgeS003G039082P03AtanH3 = N3.frac (144128050193729378425219687501117470956248181529919) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G039082P03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G039082P03AtanH3_exact : hsum (-q11EdgeS003G039082P03AtanDown ^ 2) 3 3 = q11EdgeS003G039082P03AtanH3 := by
  have hBridge1 : q11EdgeS003G039082P03AtanDown = N3.frac (77763624767) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (77763624767 : Int) * (77763624767 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6047181336902775804289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G039082P03AtanDown * q11EdgeS003G039082P03AtanDown) = N3.frac (6047181336902775804289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G039082P03AtanDown ^ 2) = (q11EdgeS003G039082P03AtanDown * q11EdgeS003G039082P03AtanDown) := pow_two q11EdgeS003G039082P03AtanDown
  have hBridge8 : (q11EdgeS003G039082P03AtanDown ^ 2) = N3.frac (6047181336902775804289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G039082P03AtanDown ^ 2)) = N3.frac (-6047181336902775804289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6047181336902775804289) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G039082P03AtanH3 = N3.frac (144128050193729378425219687501117470956248181529919) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_137148dd1d151882
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G039082P03AtanH4 = N3.frac (13243759383728795939529335) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_22acc1aace0169dc
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-6047181336902775804289 : Int) * (13243759383728795939529335 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-80087414575715782420730133970649712812734317815 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G039082P03AtanDown ^ 2)) * q11EdgeS003G039082P03AtanH4) = N3.frac (-80087414575715782420730133970649712812734317815) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-80087414575715782420730133970649712812734317815 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144128050193729378425219687501117470956248181529919 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G039082P03AtanDown ^ 2)) * q11EdgeS003G039082P03AtanH4)) = N3.frac (144128050193729378425219687501117470956248181529919) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144128050193729378425219687501117470956248181529919 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144128050193729378425219687501117470956248181529919 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G039082P03AtanDown ^ 2)) * q11EdgeS003G039082P03AtanH4)) = q11EdgeS003G039082P03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G039082P03AtanDown ^ 2) 3 2 q11EdgeS003G039082P03AtanH4 q11EdgeS003G039082P03AtanH3 q11EdgeS003G039082P03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_257b7c15084ab322 : q11EdgeS003G039082P03AtanH2 = N3.frac (1220067173615141806411814573175698802482768917328001624716261345997075391813) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G039082P03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G039082P03AtanH2_exact : hsum (-q11EdgeS003G039082P03AtanDown ^ 2) 2 4 = q11EdgeS003G039082P03AtanH2 := by
  have hBridge1 : q11EdgeS003G039082P03AtanDown = N3.frac (77763624767) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (77763624767 : Int) * (77763624767 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6047181336902775804289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G039082P03AtanDown * q11EdgeS003G039082P03AtanDown) = N3.frac (6047181336902775804289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G039082P03AtanDown ^ 2) = (q11EdgeS003G039082P03AtanDown * q11EdgeS003G039082P03AtanDown) := pow_two q11EdgeS003G039082P03AtanDown
  have hBridge8 : (q11EdgeS003G039082P03AtanDown ^ 2) = N3.frac (6047181336902775804289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G039082P03AtanDown ^ 2)) = N3.frac (-6047181336902775804289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6047181336902775804289) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G039082P03AtanH2 = N3.frac (1220067173615141806411814573175698802482768917328001624716261345997075391813) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_257b7c15084ab322
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G039082P03AtanH3 = N3.frac (144128050193729378425219687501117470956248181529919) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_137148dd1d151882
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-6047181336902775804289 : Int) * (144128050193729378425219687501117470956248181529919 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-871568455255706797882118967828745797135484641360462652402350299742022591 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G039082P03AtanDown ^ 2)) * q11EdgeS003G039082P03AtanH3) = N3.frac (-871568455255706797882118967828745797135484641360462652402350299742022591) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-871568455255706797882118967828745797135484641360462652402350299742022591 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1220067173615141806411814573175698802482768917328001624716261345997075391813 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G039082P03AtanDown ^ 2)) * q11EdgeS003G039082P03AtanH3)) = N3.frac (1220067173615141806411814573175698802482768917328001624716261345997075391813) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1220067173615141806411814573175698802482768917328001624716261345997075391813 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1220067173615141806411814573175698802482768917328001624716261345997075391813 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G039082P03AtanDown ^ 2)) * q11EdgeS003G039082P03AtanH3)) = q11EdgeS003G039082P03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G039082P03AtanDown ^ 2) 2 3 q11EdgeS003G039082P03AtanH3 q11EdgeS003G039082P03AtanH2 q11EdgeS003G039082P03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_cf926074e486f4e2 : q11EdgeS003G039082P03AtanH1 = N3.frac (2459687059046597940863576203764999586080541749932146135014266688711877709078633743026867459530859323) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G039082P03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G039082P03AtanH1_exact : hsum (-q11EdgeS003G039082P03AtanDown ^ 2) 1 5 = q11EdgeS003G039082P03AtanH1 := by
  have hBridge1 : q11EdgeS003G039082P03AtanDown = N3.frac (77763624767) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (77763624767 : Int) * (77763624767 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6047181336902775804289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G039082P03AtanDown * q11EdgeS003G039082P03AtanDown) = N3.frac (6047181336902775804289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G039082P03AtanDown ^ 2) = (q11EdgeS003G039082P03AtanDown * q11EdgeS003G039082P03AtanDown) := pow_two q11EdgeS003G039082P03AtanDown
  have hBridge8 : (q11EdgeS003G039082P03AtanDown ^ 2) = N3.frac (6047181336902775804289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G039082P03AtanDown ^ 2)) = N3.frac (-6047181336902775804289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6047181336902775804289) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G039082P03AtanH1 = N3.frac (2459687059046597940863576203764999586080541749932146135014266688711877709078633743026867459530859323) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_cf926074e486f4e2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G039082P03AtanH2 = N3.frac (1220067173615141806411814573175698802482768917328001624716261345997075391813) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_257b7c15084ab322
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-6047181336902775804289 : Int) * (1220067173615141806411814573175698802482768917328001624716261345997075391813 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-7377967442053204302673866860833106285581973389787814274566368322786074198006092249653750880885957 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G039082P03AtanDown ^ 2)) * q11EdgeS003G039082P03AtanH2) = N3.frac (-7377967442053204302673866860833106285581973389787814274566368322786074198006092249653750880885957) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-7377967442053204302673866860833106285581973389787814274566368322786074198006092249653750880885957 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2459687059046597940863576203764999586080541749932146135014266688711877709078633743026867459530859323 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G039082P03AtanDown ^ 2)) * q11EdgeS003G039082P03AtanH2)) = N3.frac (2459687059046597940863576203764999586080541749932146135014266688711877709078633743026867459530859323) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2459687059046597940863576203764999586080541749932146135014266688711877709078633743026867459530859323 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2459687059046597940863576203764999586080541749932146135014266688711877709078633743026867459530859323 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G039082P03AtanDown ^ 2)) * q11EdgeS003G039082P03AtanH2)) = q11EdgeS003G039082P03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G039082P03AtanDown ^ 2) 1 4 q11EdgeS003G039082P03AtanH2 q11EdgeS003G039082P03AtanH1 q11EdgeS003G039082P03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_3c41d7a8a4c3738d : q11EdgeS003G039082P03AtanH0 = N3.frac (8932621653893050400172443643759222379858857805839029405416724024061425634130108581468308381733350503295203121673633425511493) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G039082P03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G039082P03AtanH0_exact : hsum (-q11EdgeS003G039082P03AtanDown ^ 2) 0 6 = q11EdgeS003G039082P03AtanH0 := by
  have hBridge1 : q11EdgeS003G039082P03AtanDown = N3.frac (77763624767) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (77763624767 : Int) * (77763624767 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6047181336902775804289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G039082P03AtanDown * q11EdgeS003G039082P03AtanDown) = N3.frac (6047181336902775804289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G039082P03AtanDown ^ 2) = (q11EdgeS003G039082P03AtanDown * q11EdgeS003G039082P03AtanDown) := pow_two q11EdgeS003G039082P03AtanDown
  have hBridge8 : (q11EdgeS003G039082P03AtanDown ^ 2) = N3.frac (6047181336902775804289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G039082P03AtanDown ^ 2)) = N3.frac (-6047181336902775804289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6047181336902775804289) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G039082P03AtanH0 = N3.frac (8932621653893050400172443643759222379858857805839029405416724024061425634130108581468308381733350503295203121673633425511493) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_3c41d7a8a4c3738d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G039082P03AtanH1 = N3.frac (2459687059046597940863576203764999586080541749932146135014266688711877709078633743026867459530859323) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_cf926074e486f4e2
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-6047181336902775804289 : Int) * (2459687059046597940863576203764999586080541749932146135014266688711877709078633743026867459530859323 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-14874173678087862985316287231213764693572766314230066541510646351918376158246157923412767382327082630201369211936639036347 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G039082P03AtanDown ^ 2)) * q11EdgeS003G039082P03AtanH1) = N3.frac (-14874173678087862985316287231213764693572766314230066541510646351918376158246157923412767382327082630201369211936639036347) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-14874173678087862985316287231213764693572766314230066541510646351918376158246157923412767382327082630201369211936639036347 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8932621653893050400172443643759222379858857805839029405416724024061425634130108581468308381733350503295203121673633425511493 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G039082P03AtanDown ^ 2)) * q11EdgeS003G039082P03AtanH1)) = N3.frac (8932621653893050400172443643759222379858857805839029405416724024061425634130108581468308381733350503295203121673633425511493) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8932621653893050400172443643759222379858857805839029405416724024061425634130108581468308381733350503295203121673633425511493 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8932621653893050400172443643759222379858857805839029405416724024061425634130108581468308381733350503295203121673633425511493 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G039082P03AtanDown ^ 2)) * q11EdgeS003G039082P03AtanH1)) = q11EdgeS003G039082P03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G039082P03AtanDown ^ 2) 0 5 q11EdgeS003G039082P03AtanH1 q11EdgeS003G039082P03AtanH0 q11EdgeS003G039082P03AtanH1_exact hBridge33
theorem q11EdgeS003G039082P03AtanP0_exact : (q11EdgeS003G039082P03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G039082P03AtanP0 := by
  have hBridge1 : q11EdgeS003G039082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G039082P03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_c9fcdbe43ce5e0db : q11EdgeS003G039082P03AtanP1 = N3.frac (6047181336902775804289) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G039082P03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G039082P03AtanP1_exact : (q11EdgeS003G039082P03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G039082P03AtanP1 := by
  have hBridge1 : q11EdgeS003G039082P03AtanP1 = N3.frac (6047181336902775804289) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_c9fcdbe43ce5e0db
  have hBridge2 : q11EdgeS003G039082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G039082P03AtanDown = N3.frac (77763624767) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (77763624767 : Int) * (77763624767 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6047181336902775804289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G039082P03AtanDown * q11EdgeS003G039082P03AtanDown) = N3.frac (6047181336902775804289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G039082P03AtanDown ^ 2) = (q11EdgeS003G039082P03AtanDown * q11EdgeS003G039082P03AtanDown) := pow_two q11EdgeS003G039082P03AtanDown
  have hBridge10 : (q11EdgeS003G039082P03AtanDown ^ 2) = N3.frac (6047181336902775804289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (6047181336902775804289 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6047181336902775804289 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G039082P03AtanP0 * (q11EdgeS003G039082P03AtanDown ^ 2)) = N3.frac (6047181336902775804289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6047181336902775804289 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (6047181336902775804289 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G039082P03AtanP0 * (q11EdgeS003G039082P03AtanDown ^ 2)) = q11EdgeS003G039082P03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G039082P03AtanDown ^ 2) 0 q11EdgeS003G039082P03AtanP0 q11EdgeS003G039082P03AtanP1 q11EdgeS003G039082P03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_ef4ab63607f4125f : q11EdgeS003G039082P03AtanP2 = N3.frac (36568402121385242885392663253017650830795521) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G039082P03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G039082P03AtanP2_exact : (q11EdgeS003G039082P03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G039082P03AtanP2 := by
  have hBridge1 : q11EdgeS003G039082P03AtanP2 = N3.frac (36568402121385242885392663253017650830795521) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_ef4ab63607f4125f
  have hBridge2 : q11EdgeS003G039082P03AtanP1 = N3.frac (6047181336902775804289) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_c9fcdbe43ce5e0db
  have hBridge3 : q11EdgeS003G039082P03AtanDown = N3.frac (77763624767) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (77763624767 : Int) * (77763624767 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6047181336902775804289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G039082P03AtanDown * q11EdgeS003G039082P03AtanDown) = N3.frac (6047181336902775804289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G039082P03AtanDown ^ 2) = (q11EdgeS003G039082P03AtanDown * q11EdgeS003G039082P03AtanDown) := pow_two q11EdgeS003G039082P03AtanDown
  have hBridge10 : (q11EdgeS003G039082P03AtanDown ^ 2) = N3.frac (6047181336902775804289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6047181336902775804289 : Int) * (6047181336902775804289 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (36568402121385242885392663253017650830795521 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G039082P03AtanP1 * (q11EdgeS003G039082P03AtanDown ^ 2)) = N3.frac (36568402121385242885392663253017650830795521) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (36568402121385242885392663253017650830795521 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (36568402121385242885392663253017650830795521 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G039082P03AtanP1 * (q11EdgeS003G039082P03AtanDown ^ 2)) = q11EdgeS003G039082P03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G039082P03AtanDown ^ 2) 1 q11EdgeS003G039082P03AtanP1 q11EdgeS003G039082P03AtanP2 q11EdgeS003G039082P03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_575402decde0649b : q11EdgeS003G039082P03AtanP3 = N3.frac (221135758828796715879070436707657360400374313458680851520473789569) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G039082P03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G039082P03AtanP3_exact : (q11EdgeS003G039082P03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G039082P03AtanP3 := by
  have hBridge1 : q11EdgeS003G039082P03AtanP3 = N3.frac (221135758828796715879070436707657360400374313458680851520473789569) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_575402decde0649b
  have hBridge2 : q11EdgeS003G039082P03AtanP2 = N3.frac (36568402121385242885392663253017650830795521) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_ef4ab63607f4125f
  have hBridge3 : q11EdgeS003G039082P03AtanDown = N3.frac (77763624767) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (77763624767 : Int) * (77763624767 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6047181336902775804289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G039082P03AtanDown * q11EdgeS003G039082P03AtanDown) = N3.frac (6047181336902775804289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G039082P03AtanDown ^ 2) = (q11EdgeS003G039082P03AtanDown * q11EdgeS003G039082P03AtanDown) := pow_two q11EdgeS003G039082P03AtanDown
  have hBridge10 : (q11EdgeS003G039082P03AtanDown ^ 2) = N3.frac (6047181336902775804289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (36568402121385242885392663253017650830795521 : Int) * (6047181336902775804289 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (221135758828796715879070436707657360400374313458680851520473789569 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G039082P03AtanP2 * (q11EdgeS003G039082P03AtanDown ^ 2)) = N3.frac (221135758828796715879070436707657360400374313458680851520473789569) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (221135758828796715879070436707657360400374313458680851520473789569 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (221135758828796715879070436707657360400374313458680851520473789569 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G039082P03AtanP2 * (q11EdgeS003G039082P03AtanDown ^ 2)) = q11EdgeS003G039082P03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G039082P03AtanDown ^ 2) 2 q11EdgeS003G039082P03AtanP2 q11EdgeS003G039082P03AtanP3 q11EdgeS003G039082P03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_d1240fc9422cd3c1 : q11EdgeS003G039082P03AtanP4 = N3.frac (1337248033711332732135734865719724509256606878461627112384513125259207398112497713661441) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G039082P03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G039082P03AtanP4_exact : (q11EdgeS003G039082P03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G039082P03AtanP4 := by
  have hBridge1 : q11EdgeS003G039082P03AtanP4 = N3.frac (1337248033711332732135734865719724509256606878461627112384513125259207398112497713661441) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_d1240fc9422cd3c1
  have hBridge2 : q11EdgeS003G039082P03AtanP3 = N3.frac (221135758828796715879070436707657360400374313458680851520473789569) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_575402decde0649b
  have hBridge3 : q11EdgeS003G039082P03AtanDown = N3.frac (77763624767) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (77763624767 : Int) * (77763624767 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6047181336902775804289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G039082P03AtanDown * q11EdgeS003G039082P03AtanDown) = N3.frac (6047181336902775804289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G039082P03AtanDown ^ 2) = (q11EdgeS003G039082P03AtanDown * q11EdgeS003G039082P03AtanDown) := pow_two q11EdgeS003G039082P03AtanDown
  have hBridge10 : (q11EdgeS003G039082P03AtanDown ^ 2) = N3.frac (6047181336902775804289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (221135758828796715879070436707657360400374313458680851520473789569 : Int) * (6047181336902775804289 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (1337248033711332732135734865719724509256606878461627112384513125259207398112497713661441 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G039082P03AtanP3 * (q11EdgeS003G039082P03AtanDown ^ 2)) = N3.frac (1337248033711332732135734865719724509256606878461627112384513125259207398112497713661441) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1337248033711332732135734865719724509256606878461627112384513125259207398112497713661441 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (1337248033711332732135734865719724509256606878461627112384513125259207398112497713661441 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G039082P03AtanP3 * (q11EdgeS003G039082P03AtanDown ^ 2)) = q11EdgeS003G039082P03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G039082P03AtanDown ^ 2) 3 q11EdgeS003G039082P03AtanP3 q11EdgeS003G039082P03AtanP4 q11EdgeS003G039082P03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_cfe74f7df0565b0a : q11EdgeS003G039082P03AtanP5 = N3.frac (8086581352269105278624735491532714099556496058818010966393487313921046569302575762829807382018557021821720449) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G039082P03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G039082P03AtanP5_exact : (q11EdgeS003G039082P03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G039082P03AtanP5 := by
  have hBridge1 : q11EdgeS003G039082P03AtanP5 = N3.frac (8086581352269105278624735491532714099556496058818010966393487313921046569302575762829807382018557021821720449) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_cfe74f7df0565b0a
  have hBridge2 : q11EdgeS003G039082P03AtanP4 = N3.frac (1337248033711332732135734865719724509256606878461627112384513125259207398112497713661441) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_d1240fc9422cd3c1
  have hBridge3 : q11EdgeS003G039082P03AtanDown = N3.frac (77763624767) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (77763624767 : Int) * (77763624767 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6047181336902775804289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G039082P03AtanDown * q11EdgeS003G039082P03AtanDown) = N3.frac (6047181336902775804289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G039082P03AtanDown ^ 2) = (q11EdgeS003G039082P03AtanDown * q11EdgeS003G039082P03AtanDown) := pow_two q11EdgeS003G039082P03AtanDown
  have hBridge10 : (q11EdgeS003G039082P03AtanDown ^ 2) = N3.frac (6047181336902775804289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1337248033711332732135734865719724509256606878461627112384513125259207398112497713661441 : Int) * (6047181336902775804289 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (8086581352269105278624735491532714099556496058818010966393487313921046569302575762829807382018557021821720449 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G039082P03AtanP4 * (q11EdgeS003G039082P03AtanDown ^ 2)) = N3.frac (8086581352269105278624735491532714099556496058818010966393487313921046569302575762829807382018557021821720449) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8086581352269105278624735491532714099556496058818010966393487313921046569302575762829807382018557021821720449 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (8086581352269105278624735491532714099556496058818010966393487313921046569302575762829807382018557021821720449 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G039082P03AtanP4 * (q11EdgeS003G039082P03AtanDown ^ 2)) = q11EdgeS003G039082P03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G039082P03AtanDown ^ 2) 4 q11EdgeS003G039082P03AtanP4 q11EdgeS003G039082P03AtanP5 q11EdgeS003G039082P03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_525e4cbaf01f6448 : q11EdgeS003G039082P03AtanP6 = N3.frac (48901023832787744674561750965410275759440418565024040284312108217561228450949957732557130757105677097936804910300652066315693205761) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS003G039082P03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G039082P03AtanP6_exact : (q11EdgeS003G039082P03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G039082P03AtanP6 := by
  have hBridge1 : q11EdgeS003G039082P03AtanP6 = N3.frac (48901023832787744674561750965410275759440418565024040284312108217561228450949957732557130757105677097936804910300652066315693205761) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_525e4cbaf01f6448
  have hBridge2 : q11EdgeS003G039082P03AtanP5 = N3.frac (8086581352269105278624735491532714099556496058818010966393487313921046569302575762829807382018557021821720449) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_cfe74f7df0565b0a
  have hBridge3 : q11EdgeS003G039082P03AtanDown = N3.frac (77763624767) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (77763624767 : Int) * (77763624767 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6047181336902775804289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G039082P03AtanDown * q11EdgeS003G039082P03AtanDown) = N3.frac (6047181336902775804289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G039082P03AtanDown ^ 2) = (q11EdgeS003G039082P03AtanDown * q11EdgeS003G039082P03AtanDown) := pow_two q11EdgeS003G039082P03AtanDown
  have hBridge10 : (q11EdgeS003G039082P03AtanDown ^ 2) = N3.frac (6047181336902775804289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (8086581352269105278624735491532714099556496058818010966393487313921046569302575762829807382018557021821720449 : Int) * (6047181336902775804289 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (48901023832787744674561750965410275759440418565024040284312108217561228450949957732557130757105677097936804910300652066315693205761 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G039082P03AtanP5 * (q11EdgeS003G039082P03AtanDown ^ 2)) = N3.frac (48901023832787744674561750965410275759440418565024040284312108217561228450949957732557130757105677097936804910300652066315693205761) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (48901023832787744674561750965410275759440418565024040284312108217561228450949957732557130757105677097936804910300652066315693205761 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (48901023832787744674561750965410275759440418565024040284312108217561228450949957732557130757105677097936804910300652066315693205761 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G039082P03AtanP5 * (q11EdgeS003G039082P03AtanDown ^ 2)) = q11EdgeS003G039082P03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G039082P03AtanDown ^ 2) 5 q11EdgeS003G039082P03AtanP5 q11EdgeS003G039082P03AtanP6 q11EdgeS003G039082P03AtanP5_exact hBridge19
def q11EdgeS003G039082P03AtanSeries : QI := ⟨((10916877599868829098822651898527277274833818256338302780103060407275809706601998879340287279686362827008736618841286319273691206998103416354763989092818037843273 : Rat) / (45045 * 2 ^ 520)), ((10916877600009474615127251389950037333789999888106983299865627617540169326372070155056407535198324232365420823725195892688878948202221922368830180792245789842103 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS003G039082P03AtanShifted : QI := ⟨((4653322024647060855726455427114752596121969433649424727921138360017242074420340555940487752815844280689856032162624848958297218025268303746690300196487047701163553400434534649 : Rat) / (4295825958251953125 * 2 ^ 520)), ((4653322024660473857417684703964818149173683506188115473964769810990687471982009417542806807248532881442166299029070847516736477893007767673420298942298032142860425835467691783 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS003G039082P03AtanPositive : QI := ⟨((18508050953800023072555283923900580307755749307743811083923012515681929682202692235065799140451354470044510526968782246893492737566724327733683473036316912000624493896678320377 : Rat) / (4295825958251953125 * 2 ^ 520)), ((18508050953813436074320238140716986716074835445229301431872443287137380006485498526506063368313567353459179244489638421831362842777726763359718567442682600207364958094343198471 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS003G039082P03AtanValue : QI := ⟨((1380117585749 : Rat) / 1099511627776), ((1380117585751 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_5c73f966dca54697 : q11EdgeS003G039082P03AtanSeries.lo = N3.frac (10916877599868829098822651898527277274833818256338302780103060407275809706601998879340287279686362827008736618841286319273691206998103416354763989092818037843273) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G039082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c58f9f824b538bbc : q11EdgeS003G039082P03AtanSeries.hi = N3.frac (10916877600009474615127251389950037333789999888106983299865627617540169326372070155056407535198324232365420823725195892688878948202221922368830180792245789842103) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G039082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G039082P03AtanSeries_exact : atser q11EdgeS003G039082P03AtanRatio = q11EdgeS003G039082P03AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G039082P03AtanRatio q11EdgeS003G039082P03AtanDown q11EdgeS003G039082P03AtanUp q11EdgeS003G039082P03AtanH0 q11EdgeS003G039082P03AtanP6 q11EdgeS003G039082P03AtanSeries
    q11EdgeS003G039082P03AtanDown_exact q11EdgeS003G039082P03AtanUp_exact q11EdgeS003G039082P03AtanH0_exact q11EdgeS003G039082P03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G039082P03AtanDown = N3.frac (77763624767) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G039082P03AtanUp = N3.frac (1215056637) (17179869184) := rfl
  have hBridge6 : q11EdgeS003G039082P03AtanH0 = N3.frac (8932621653893050400172443643759222379858857805839029405416724024061425634130108581468308381733350503295203121673633425511493) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_3c41d7a8a4c3738d
  have hBridge7 : q11EdgeS003G039082P03AtanP6 = N3.frac (48901023832787744674561750965410275759440418565024040284312108217561228450949957732557130757105677097936804910300652066315693205761) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_525e4cbaf01f6448
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (77763624767 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 77763624767 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS003G039082P03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (77763624767 : Int) * (8932621653893050400172443643759222379858857805839029405416724024061425634130108581468308381733350503295203121673633425511493 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (694633038478918116068029099606746390443052956834475224286305244273506982371568792186268182899353265587938772584875474738984586697947131 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G039082P03AtanDown * q11EdgeS003G039082P03AtanH0) = N3.frac (694633038478918116068029099606746390443052956834475224286305244273506982371568792186268182899353265587938772584875474738984586697947131) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (77763624767 : Int) * (48901023832787744674561750965410275759440418565024040284312108217561228450949957732557130757105677097936804910300652066315693205761 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (3802720868055030328428822532244664680363120667183950059003538780145128569107237177809082855585720492809423206923503000440396766616289726682687 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS003G039082P03AtanDown * q11EdgeS003G039082P03AtanP6) = N3.frac (3802720868055030328428822532244664680363120667183950059003538780145128569107237177809082855585720492809423206923503000440396766616289726682687) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (3802720868055030328428822532244664680363120667183950059003538780145128569107237177809082855585720492809423206923503000440396766616289726682687 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (3802720868055030328428822532244664680363120667183950059003538780145128569107237177809082855585720492809423206923503000440396766616289726682687 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS003G039082P03AtanDown * q11EdgeS003G039082P03AtanP6) / (13 : Rat)) = N3.frac (3802720868055030328428822532244664680363120667183950059003538780145128569107237177809082855585720492809423206923503000440396766616289726682687) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((694633038478918116068029099606746390443052956834475224286305244273506982371568792186268182899353265587938772584875474738984586697947131 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (3802720868055030328428822532244664680363120667183950059003538780145128569107237177809082855585720492809423206923503000440396766616289726682687 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (10916877599868829098822651898527277274833818256338302780103060407275809706601998879340287279686362827008736618841286319273691206998103416354763989092818037843273 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS003G039082P03AtanDown * q11EdgeS003G039082P03AtanH0) - ((q11EdgeS003G039082P03AtanDown * q11EdgeS003G039082P03AtanP6) / (13 : Rat))) = N3.frac (10916877599868829098822651898527277274833818256338302780103060407275809706601998879340287279686362827008736618841286319273691206998103416354763989092818037843273) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((694633038478918116068029099606746390443052956834475224286305244273506982371568792186268182899353265587938772584875474738984586697947131 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (3802720868055030328428822532244664680363120667183950059003538780145128569107237177809082855585720492809423206923503000440396766616289726682687 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (10916877599868855451678267519887453286573966711864537696529283992049718601125745285081271192840005043952925827884301488576515186873896468304356639980623948864183 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS003G039082P03AtanDown * q11EdgeS003G039082P03AtanH0) + ((q11EdgeS003G039082P03AtanDown * q11EdgeS003G039082P03AtanP6) / (13 : Rat))) = N3.frac (10916877599868855451678267519887453286573966711864537696529283992049718601125745285081271192840005043952925827884301488576515186873896468304356639980623948864183) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1215056637 : Int) * 1099511627776 - (77763624767 : Int) * 17179869184) * (1099511627776 : Int) = (1 : Int) * 17179869184 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS003G039082P03AtanUp - q11EdgeS003G039082P03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((10916877599868855451678267519887453286573966711864537696529283992049718601125745285081271192840005043952925827884301488576515186873896468304356639980623948864183 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (10916877600009474615127251389950037333789999888106983299865627617540169326372070155056407535198324232365420823725195892688878948202221922368830180792245789842103 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS003G039082P03AtanDown * q11EdgeS003G039082P03AtanH0) + ((q11EdgeS003G039082P03AtanDown * q11EdgeS003G039082P03AtanP6) / (13 : Rat))) + (q11EdgeS003G039082P03AtanUp - q11EdgeS003G039082P03AtanDown)) = N3.frac (10916877600009474615127251389950037333789999888106983299865627617540169326372070155056407535198324232365420823725195892688878948202221922368830180792245789842103) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS003G039082P03AtanSeries.lo = N3.frac (10916877599868829098822651898527277274833818256338302780103060407275809706601998879340287279686362827008736618841286319273691206998103416354763989092818037843273) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5c73f966dca54697
  have hBridge52 : q11EdgeS003G039082P03AtanSeries.hi = N3.frac (10916877600009474615127251389950037333789999888106983299865627617540169326372070155056407535198324232365420823725195892688878948202221922368830180792245789842103) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c58f9f824b538bbc
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (10916877599868829098822651898527277274833818256338302780103060407275809706601998879340287279686362827008736618841286319273691206998103416354763989092818037843273 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (10916877599868829098822651898527277274833818256338302780103060407275809706601998879340287279686362827008736618841286319273691206998103416354763989092818037843273 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS003G039082P03AtanDown * q11EdgeS003G039082P03AtanH0) - ((q11EdgeS003G039082P03AtanDown * q11EdgeS003G039082P03AtanP6) / (13 : Rat))) = q11EdgeS003G039082P03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (10916877600009474615127251389950037333789999888106983299865627617540169326372070155056407535198324232365420823725195892688878948202221922368830180792245789842103 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (10916877600009474615127251389950037333789999888106983299865627617540169326372070155056407535198324232365420823725195892688878948202221922368830180792245789842103 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS003G039082P03AtanDown * q11EdgeS003G039082P03AtanH0) + ((q11EdgeS003G039082P03AtanDown * q11EdgeS003G039082P03AtanP6) / (13 : Rat))) + (q11EdgeS003G039082P03AtanUp - q11EdgeS003G039082P03AtanDown)) = q11EdgeS003G039082P03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_4fb87e266c913d6d : q11EdgeS003G039082P03AtanShifted.lo = N3.frac (4653322024647060855726455427114752596121969433649424727921138360017242074420340555940487752815844280689856032162624848958297218025268303746690300196487047701163553400434534649) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G039082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_22f0b02280bef040 : q11EdgeS003G039082P03AtanShifted.hi = N3.frac (4653322024660473857417684703964818149173683506188115473964769810990687471982009417542806807248532881442166299029070847516736477893007767673420298942298032142860425835467691783) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G039082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G039082P03AtanShifted_exact : atanS q11EdgeS003G039082P03AtanReduced = q11EdgeS003G039082P03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G039082P03AtanReduced q11EdgeS003G039082P03AtanRatio q11EdgeS003G039082P03AtanIndex q11EdgeS003G039082P03AtanSeries q11EdgeS003G039082P03AtanShifted
    q11EdgeS003G039082P03AtanIndex_exact q11EdgeS003G039082P03AtanRatio_exact q11EdgeS003G039082P03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G039082P03AtanSeries.lo = N3.frac (10916877599868829098822651898527277274833818256338302780103060407275809706601998879340287279686362827008736618841286319273691206998103416354763989092818037843273) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5c73f966dca54697
  have hBridge9 : q11EdgeS003G039082P03AtanSeries.hi = N3.frac (10916877600009474615127251389950037333789999888106983299865627617540169326372070155056407535198324232365420823725195892688878948202221922368830180792245789842103) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c58f9f824b538bbc
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (10916877599868829098822651898527277274833818256338302780103060407275809706601998879340287279686362827008736618841286319273691206998103416354763989092818037843273 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (4653322024647060855726455427114752596121969433649424727921138360017242074420340555940487752815844280689856032162624848958297218025268303746690300196487047701163553400434534649 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS003G039082P03AtanSeries.lo) = N3.frac (4653322024647060855726455427114752596121969433649424727921138360017242074420340555940487752815844280689856032162624848958297218025268303746690300196487047701163553400434534649) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (10916877600009474615127251389950037333789999888106983299865627617540169326372070155056407535198324232365420823725195892688878948202221922368830180792245789842103 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (4653322024660473857417684703964818149173683506188115473964769810990687471982009417542806807248532881442166299029070847516736477893007767673420298942298032142860425835467691783 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS003G039082P03AtanSeries.hi) = N3.frac (4653322024660473857417684703964818149173683506188115473964769810990687471982009417542806807248532881442166299029070847516736477893007767673420298942298032142860425835467691783) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G039082P03AtanShifted.lo = N3.frac (4653322024647060855726455427114752596121969433649424727921138360017242074420340555940487752815844280689856032162624848958297218025268303746690300196487047701163553400434534649) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4fb87e266c913d6d
  have hBridge21 : q11EdgeS003G039082P03AtanShifted.hi = N3.frac (4653322024660473857417684703964818149173683506188115473964769810990687471982009417542806807248532881442166299029070847516736477893007767673420298942298032142860425835467691783) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_22f0b02280bef040
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (4653322024647060855726455427114752596121969433649424727921138360017242074420340555940487752815844280689856032162624848958297218025268303746690300196487047701163553400434534649 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (4653322024647060855726455427114752596121969433649424727921138360017242074420340555940487752815844280689856032162624848958297218025268303746690300196487047701163553400434534649 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS003G039082P03AtanSeries.lo) = q11EdgeS003G039082P03AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (4653322024660473857417684703964818149173683506188115473964769810990687471982009417542806807248532881442166299029070847516736477893007767673420298942298032142860425835467691783 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (4653322024660473857417684703964818149173683506188115473964769810990687471982009417542806807248532881442166299029070847516736477893007767673420298942298032142860425835467691783 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS003G039082P03AtanSeries.hi) = q11EdgeS003G039082P03AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G039082P03AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_171b257f838c6f1f : q11EdgeS003G039082P03AtanPositive.lo = N3.frac (18508050953800023072555283923900580307755749307743811083923012515681929682202692235065799140451354470044510526968782246893492737566724327733683473036316912000624493896678320377) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G039082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7a3201bac5243591 : q11EdgeS003G039082P03AtanPositive.hi = N3.frac (18508050953813436074320238140716986716074835445229301431872443287137380006485498526506063368313567353459179244489638421831362842777726763359718567442682600207364958094343198471) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G039082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G039082P03AtanPositive_exact : atanP q11EdgeS003G039082P03AtanMagnitude = q11EdgeS003G039082P03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G039082P03AtanMagnitude q11EdgeS003G039082P03AtanReduced q11EdgeS003G039082P03AtanShifted q11EdgeS003G039082P03AtanPositive
    q11EdgeS003G039082P03AtanReduced_exact q11EdgeS003G039082P03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G039082P03AtanMagnitude = N3.frac (2167522610528060397279) (707693003912500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (707693003912500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 707693003912499999999 rfl
  have hInt7 : (1 : Int) * 707693003912500000000 < (2167522610528060397279 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1459829606615560397278 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G039082P03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G039082P03AtanShifted.lo = N3.frac (4653322024647060855726455427114752596121969433649424727921138360017242074420340555940487752815844280689856032162624848958297218025268303746690300196487047701163553400434534649) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4fb87e266c913d6d
  have hBridge24 : q11EdgeS003G039082P03AtanShifted.hi = N3.frac (4653322024660473857417684703964818149173683506188115473964769810990687471982009417542806807248532881442166299029070847516736477893007767673420298942298032142860425835467691783) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_22f0b02280bef040
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (4653322024660473857417684703964818149173683506188115473964769810990687471982009417542806807248532881442166299029070847516736477893007767673420298942298032142860425835467691783 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (18508050953800023072555283923900580307755749307743811083923012515681929682202692235065799140451354470044510526968782246893492737566724327733683473036316912000624493896678320377 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G039082P03AtanShifted.hi) = N3.frac (18508050953800023072555283923900580307755749307743811083923012515681929682202692235065799140451354470044510526968782246893492737566724327733683473036316912000624493896678320377) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (4653322024647060855726455427114752596121969433649424727921138360017242074420340555940487752815844280689856032162624848958297218025268303746690300196487047701163553400434534649 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (18508050953813436074320238140716986716074835445229301431872443287137380006485498526506063368313567353459179244489638421831362842777726763359718567442682600207364958094343198471 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G039082P03AtanShifted.lo) = N3.frac (18508050953813436074320238140716986716074835445229301431872443287137380006485498526506063368313567353459179244489638421831362842777726763359718567442682600207364958094343198471) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G039082P03AtanPositive.lo = N3.frac (18508050953800023072555283923900580307755749307743811083923012515681929682202692235065799140451354470044510526968782246893492737566724327733683473036316912000624493896678320377) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_171b257f838c6f1f
  have hBridge46 : q11EdgeS003G039082P03AtanPositive.hi = N3.frac (18508050953813436074320238140716986716074835445229301431872443287137380006485498526506063368313567353459179244489638421831362842777726763359718567442682600207364958094343198471) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7a3201bac5243591
  have hInt47 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (18508050953800023072555283923900580307755749307743811083923012515681929682202692235065799140451354470044510526968782246893492737566724327733683473036316912000624493896678320377 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (18508050953800023072555283923900580307755749307743811083923012515681929682202692235065799140451354470044510526968782246893492737566724327733683473036316912000624493896678320377 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G039082P03AtanShifted.hi) = q11EdgeS003G039082P03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (18508050953813436074320238140716986716074835445229301431872443287137380006485498526506063368313567353459179244489638421831362842777726763359718567442682600207364958094343198471 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (18508050953813436074320238140716986716074835445229301431872443287137380006485498526506063368313567353459179244489638421831362842777726763359718567442682600207364958094343198471 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G039082P03AtanShifted.lo) = q11EdgeS003G039082P03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G039082P03AtanValue_exact : atanI q11EdgeS003G039082P03AtanArgument = q11EdgeS003G039082P03AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G039082P03AtanArgument q11EdgeS003G039082P03AtanMagnitude q11EdgeS003G039082P03AtanPositive q11EdgeS003G039082P03AtanValue
    q11EdgeS003G039082P03AtanMagnitude_exact q11EdgeS003G039082P03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G039082P03AtanArgument = N3.frac (2167522610528060397279) (707693003912500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (707693003912500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 707693003912499999999 rfl
  have hInt7 : (0 : Int) * 707693003912500000000 ≤ (2167522610528060397279 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2167522610528060397279 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G039082P03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G039082P03AtanPositive.lo = N3.frac (18508050953800023072555283923900580307755749307743811083923012515681929682202692235065799140451354470044510526968782246893492737566724327733683473036316912000624493896678320377) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_171b257f838c6f1f
  have hBridge10 : q11EdgeS003G039082P03AtanPositive.hi = N3.frac (18508050953813436074320238140716986716074835445229301431872443287137380006485498526506063368313567353459179244489638421831362842777726763359718567442682600207364958094343198471) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7a3201bac5243591
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1380117585749 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) ≤ (18508050953800023072555283923900580307755749307743811083923012515681929682202692235065799140451354470044510526968782246893492737566724327733683473036316912000624493896678320377 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 6552242645744345697392224102323457638109593774052787946305418631021399437711832261386047831140789111354978683902798380372616927153135825142971893556266204872957197164899991552 rfl
  have hInt13 : (18508050953800023072555283923900580307755749307743811083923012515681929682202692235065799140451354470044510526968782246893492737566724327733683473036316912000624493896678320377 : Int) * 1099511627776 < ((1380117585749 : Int)+1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 8192745347523825356082188887036462743050270322348197397922067336567635248193024271085642299741246164531190384749795959488402204957804927865746458970077987127042802835100008447 rfl
  have hBridge14 : (rdn q11EdgeS003G039082P03AtanPositive.lo) = N3.frac (1380117585749) 1099511627776 := root129_rdn_cert (1380117585749 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1380117585751 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (18508050953813436074320238140716986716074835445229301431872443287137380006485498526506063368313567353459179244489638421831362842777726763359718567442682600207364958094343198471 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 6555006056423346525840053666639644292377753733067053857683555382727770022585752373239817784959668632611713750368779087509265734924695327779223797537616218013317128443444330495 rfl
  have hInt17 : (18508050953813436074320238140716986716074835445229301431872443287137380006485498526506063368313567353459179244489638421831362842777726763359718567442682600207364958094343198471 : Int) * 1099511627776 ≤ (1380117585751 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 8189981936844824527634359322720276088782110363333931486543930584861264663319104159231872345922366643274455318283815252351753397186245425229494554988727973986682871556555669504 rfl
  have hBridge18 : (rup q11EdgeS003G039082P03AtanPositive.hi) = N3.frac (1380117585751) 1099511627776 := root129_rup_cert (1380117585751 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G039082P03AtanValue.lo = N3.frac (1380117585749) (1099511627776) := rfl
  have hBridge20 : q11EdgeS003G039082P03AtanValue.hi = N3.frac (1380117585751) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1380117585749 : Int) * 1099511627776 = (1380117585749 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G039082P03AtanPositive.lo) = q11EdgeS003G039082P03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1380117585751 : Int) * 1099511627776 = (1380117585751 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G039082P03AtanPositive.hi) = q11EdgeS003G039082P03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G039082P03 : EV := ⟨⟨((-43494727895 : Rat) / 549755813888), ((-86989455713 : Rat) / 1099511627776)⟩, ⟨((74459067727 : Rat) / 137438953472), ((297836270931 : Rat) / 549755813888)⟩, ⟨((1380117585749 : Rat) / 1099511627776), ((1380117585751 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS003G039082P03AtU_exact : edge q11EdgeS003G039082P03U q11EdgeS003G039082Y = q11EdgeS003G039082P03 := by
  refine q11Edge082_exact q11EdgeS003G039082P03U q11EdgeS003G039082Y q11EdgeS003G039082P03LogArgument q11EdgeS003G039082P03AtanArgument q11EdgeS003G039082P03LogValue q11EdgeS003G039082P03AtanValue q11EdgeS003G039082P03
    q11EdgeS003G039082P03LogArgument_exact q11EdgeS003G039082P03AtanArgument_exact q11EdgeS003G039082P03LogValue_exact q11EdgeS003G039082P03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G039082P03U = N3.frac (2167522610528060397279) (1326402721197032511250) := rfl
  have hBridge5 : q11EdgeS003G039082Y = N3.frac (566154403130000000) (1061122176957626009) := rfl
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
  have hInt17 : 0 < (1326402721197032511250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1326402721197032511249 rfl
  have hInt18 : (0 : Int) * 1326402721197032511250 ≤ (2167522610528060397279 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2167522610528060397279 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G039082P03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1061122176957626009 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1061122176957626008 rfl
  have hInt22 : (0 : Int) * 1061122176957626009 ≤ (566154403130000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 566154403130000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G039082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G039082P03LogValue.lo = N3.frac (74459067727) (68719476736) := rfl
  have hBridge25 : q11EdgeS003G039082P03LogValue.hi = N3.frac (297836270931) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (74459067727 : Int) * (137438953472 : Int) = (74459067727 : Int) * 2 * 68719476736 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G039082P03LogValue.lo) = N3.frac (74459067727) (137438953472) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (297836270931 : Int) * (549755813888 : Int) = (297836270931 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G039082P03LogValue.hi) = N3.frac (297836270931) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G039082P03AtanValue.lo = N3.frac (1380117585749) (1099511627776) := rfl
  have hBridge37 : q11EdgeS003G039082P03AtanValue.hi = N3.frac (1380117585751) (1099511627776) := rfl
  have hInt38 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((74459067727 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (-62979885745 : Int) * 137438953472 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G039082P03LogValue.lo) - (1 : Rat)) = N3.frac (-62979885745) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1326402721197032511250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (36459880376746627891632013312000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (2167522610528060397279 : Int) * (-62979885745 : Int) * (36459880376746627891632013312000 : Int) = (-27302065272152275587418145777571 : Int) * 1326402721197032511250 * 137438953472 := rfl
  have hBridge47 : (q11EdgeS003G039082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G039082P03LogValue.lo) - (1 : Rat))) = N3.frac (-27302065272152275587418145777571) (36459880376746627891632013312000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1061122176957626009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (9114970094186656972908003328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (566154403130000000 : Int) * (1380117585749 : Int) * (9114970094186656972908003328 : Int) = (6104372250069856945268515625 : Int) * 1061122176957626009 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS003G039082Y * q11EdgeS003G039082P03AtanValue.lo) = N3.frac (6104372250069856945268515625) (9114970094186656972908003328) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (36459880376746627891632013312000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (9114970094186656972908003328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (36459880376746627891632013312000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-27302065272152275587418145777571 : Int) * 9114970094186656972908003328 + (6104372250069856945268515625 : Int) * 36459880376746627891632013312000) * (36459880376746627891632013312000 : Int) = (-2884576271872847806344083277571 : Int) * 36459880376746627891632013312000 * 9114970094186656972908003328 := rfl
  have hBridge57 : ((q11EdgeS003G039082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G039082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS003G039082Y * q11EdgeS003G039082P03AtanValue.lo)) = N3.frac (-2884576271872847806344083277571) (36459880376746627891632013312000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((297836270931 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-251919542957 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G039082P03LogValue.hi) - (1 : Rat)) = N3.frac (-251919542957) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1326402721197032511250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (729197607534932557832640266240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (2167522610528060397279 : Int) * (-251919542957 : Int) * (729197607534932557832640266240000 : Int) = (-546041305393192491706217526414003 : Int) * 1326402721197032511250 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS003G039082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G039082P03LogValue.hi) - (1 : Rat))) = N3.frac (-546041305393192491706217526414003) (729197607534932557832640266240000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1061122176957626009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (9114970094186656972908003328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (566154403130000000 : Int) * (1380117585751 : Int) * (9114970094186656972908003328 : Int) = (6104372250078703107817421875 : Int) * 1061122176957626009 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS003G039082Y * q11EdgeS003G039082P03AtanValue.hi) = N3.frac (6104372250078703107817421875) (9114970094186656972908003328) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (729197607534932557832640266240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (9114970094186656972908003328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (729197607534932557832640266240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-546041305393192491706217526414003 : Int) * 9114970094186656972908003328 + (6104372250078703107817421875 : Int) * 729197607534932557832640266240000) * (729197607534932557832640266240000 : Int) = (-57691525386896243080823776414003 : Int) * 729197607534932557832640266240000 * 9114970094186656972908003328 := rfl
  have hBridge77 : ((q11EdgeS003G039082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G039082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS003G039082Y * q11EdgeS003G039082P03AtanValue.hi)) = N3.frac (-57691525386896243080823776414003) (729197607534932557832640266240000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (36459880376746627891632013312000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-86989455790 : Int) * 36459880376746627891632013312000 ≤ (-2884576271872847806344083277571 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10748915360610108884324035067904 rfl
  have hInt80 : (-2884576271872847806344083277571 : Int) * 1099511627776 < ((-86989455790 : Int)+1) * 36459880376746627891632013312000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25710965016136519007307978244095 rfl
  have hBridge81 : (rdn ((q11EdgeS003G039082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G039082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS003G039082Y * q11EdgeS003G039082P03AtanValue.lo))) = N3.frac (-86989455790) 1099511627776 := root129_rdn_cert (-86989455790 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (729197607534932557832640266240000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-86989455713 : Int)-1) * 729197607534932557832640266240000 < (-57691525386896243080823776414003 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 388052037343676727813734685212671 rfl
  have hInt84 : (-57691525386896243080823776414003 : Int) * 1099511627776 ≤ (-86989455713 : Int) * 729197607534932557832640266240000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 341145570191255830018905581027328 rfl
  have hBridge85 : (rup ((q11EdgeS003G039082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G039082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS003G039082Y * q11EdgeS003G039082P03AtanValue.hi))) = N3.frac (-86989455713) 1099511627776 := root129_rup_cert (-86989455713 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G039082P03.g.lo = N3.frac (-43494727895) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-86989455790 : Int) * 549755813888 = (-43494727895 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G039082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G039082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS003G039082Y * q11EdgeS003G039082P03AtanValue.lo))) = q11EdgeS003G039082P03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G039082P03.g.hi = N3.frac (-86989455713) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-86989455713 : Int) * 1099511627776 = (-86989455713 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G039082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G039082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS003G039082Y * q11EdgeS003G039082P03AtanValue.hi))) = q11EdgeS003G039082P03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G039082P03.l.lo = N3.frac (74459067727) (137438953472) := rfl
  have hInt97 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (74459067727 : Int) * 137438953472 = (74459067727 : Int) * 137438953472 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G039082P03LogValue.lo) = q11EdgeS003G039082P03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G039082P03.l.hi = N3.frac (297836270931) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (297836270931 : Int) * 549755813888 = (297836270931 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G039082P03LogValue.hi) = q11EdgeS003G039082P03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G039082P03.a.lo = N3.frac (1380117585749) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1380117585749 : Int) * 1099511627776 = (1380117585749 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS003G039082P03AtanValue.lo = q11EdgeS003G039082P03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G039082P03.a.hi = N3.frac (1380117585751) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1380117585751 : Int) * 1099511627776 = (1380117585751 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS003G039082P03AtanValue.hi = q11EdgeS003G039082P03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G039082P03_exact : edge (q11EdgeS003G039082X - pinnedEdge 3) q11EdgeS003G039082Y = q11EdgeS003G039082P03 := by
  rw [q11EdgeS003G039082P03U_exact]
  exact q11EdgeS003G039082P03AtU_exact

end Li2Lean.P0.Q11Data
end
